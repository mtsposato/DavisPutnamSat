open DPSAT.Formula
open DPSAT.Dp

(* ------------------------------------------------------------------ *)
(* Settings                                                            *)
(* ------------------------------------------------------------------ *)

let timeout_s = 10        (* per instance; a family stops at its first timeout *)

(* ------------------------------------------------------------------ *)
(* Helpers                                                             *)
(* ------------------------------------------------------------------ *)

let var s = Atom (P s)
let nvar s = Neg (Atom (P s))

let conj_list = function
  | [] -> failwith "conj_list: empty"
  | h :: t -> List.fold_left (fun a c -> Conj (a, c)) h t

let disj_list = function
  | [] -> failwith "disj_list: empty"
  | h :: t -> List.fold_left (fun a c -> Disj (a, c)) h t

let name i = "x" ^ string_of_int i

(* ------------------------------------------------------------------ *)
(* Families of formulas                                                *)
(* ------------------------------------------------------------------ *)

(* x1 & (x1 -> x2) & ... & (x_{n-1} -> x_n) & ~x_n
   Unsat, solved by unit propagation alone. Should scale well. *)
let chain n _rep =
  let imps = List.init (n - 1) (fun i -> Imp (var (name (i + 1)), var (name (i + 2)))) in
  conj_list ((var (name 1) :: imps) @ [nvar (name n)])

(* All 2^k sign combinations over k variables. Unsat, every atom appears in
   both polarities, there are no units: pure resolution. Clause count doubles
   with every step. *)
let all_signs k _rep =
  let rec go i acc =
    if i > k then [acc]
    else
      go (i + 1) (acc @ [var (name i)]) @ go (i + 1) (acc @ [nvar (name i)]) in
  conj_list (List.map disj_list (List.map (fun ls -> ls) (go 1 [])))

(* Random 3-SAT with n variables and m clauses. *)
let random_3sat ratio n rep =
  Random.init (n * 1000 + rep);
  let m = int_of_float (ratio *. float_of_int n) in
  let lit v = if Random.bool () then var (name v) else nvar (name v) in
  let clause () =
    let rec pick acc =
      if List.length acc = 3 then acc
      else
        let v = 1 + Random.int n in
        if List.mem v acc then pick acc else pick (v :: acc) in
    let vs = if n >= 3 then pick [] else [1] in
    disj_list (List.map lit vs) in
  conj_list (List.init m (fun _ -> clause ()))

(* Pigeonhole: n+1 pigeons, n holes. Unsat, and famously hard for resolution. *)
let pigeonhole n _rep =
  let p i j = "p" ^ string_of_int i ^ "_" ^ string_of_int j in
  let pigeons = List.init (n + 1) (fun i -> i + 1) in
  let holes = List.init n (fun j -> j + 1) in
  let each_pigeon_somewhere =
    List.map (fun i -> disj_list (List.map (fun j -> var (p i j)) holes)) pigeons in
  let no_sharing =
    List.concat_map (fun j ->
      List.concat_map (fun i ->
        List.filter_map (fun i' ->
          if i < i' then Some (Disj (nvar (p i j), nvar (p i' j))) else None)
          pigeons)
        pigeons)
      holes in
  conj_list (each_pigeon_somewhere @ no_sharing)

(* ------------------------------------------------------------------ *)
(* FOL families: each returns (max_levels, formula)                    *)
(* ------------------------------------------------------------------ *)

let v x = Var x
let a = Const "a"
let pr s l = Atom (Rel (s, l))

(* P1(a) & forall x. (P1(x)->P2(x)) & ... & ~Pn(a)
   Unsat at H0 with a single instance: scales the matrix only. *)
let fol_chain n _rep =
  let p i t = pr ("P" ^ string_of_int i) [t] in
  let imps =
    List.init (n - 1) (fun i -> Imp (p (i + 1) (v "x"), p (i + 2) (v "x"))) in
  (1, conj_list [p 1 a; Forall ("x", conj_list imps); Neg (p n a)])

(* P(a) & forall x. (P(x) -> P(f(x))) & ~P(f^n(a))
   Unsat, needs n levels, each one term bigger. *)
let fol_depth n _rep =
  let p t = pr "P" [t] in
  let f t = Fun ("f", [t]) in
  let rec iter k t = if k = 0 then t else iter (k - 1) (f t) in
  let step = Forall ("x", Imp (p (v "x"), p (f (v "x")))) in
  (n, conj_list [p a; step; Neg (p (iter n a))])

(* Transitivity along a path of n constants. Unsat at H0, n^3 instances. *)
let fol_transitive n _rep =
  let r t u = pr "R" [t; u] in
  let k i = Const ("a" ^ string_of_int i) in
  let edges = List.init (n - 1) (fun i -> r (k i) (k (i + 1))) in
  let trans =
    Forall ("x", Forall ("y", Forall ("z",
      Imp (Conj (r (v "x") (v "y"), r (v "y") (v "z")), r (v "x") (v "z"))))) in
  (1, conj_list (edges @ [trans; Neg (r (k 0) (k (n - 1)))]))

(* Binary function: level sizes are 1, 2, 5, 26, 677. Unsat, needs n levels. *)
let fol_binary n _rep =
  let p t = pr "P" [t] in
  let g t u = Fun ("g", [t; u]) in
  let rec target k = if k = 0 then a else g (target (k - 1)) a in
  let step =
    Forall ("x", Forall ("y",
      Imp (Conj (p (v "x"), p (v "y")), p (g (v "x") (v "y"))))) in
  (n, conj_list [p a; step; Neg (p (target n))])

(* forall x exists y. R(x,y): satisfiable with an infinite universe, so
   all n levels are explored without a refutation. *)
let fol_no_proof n _rep =
  (n, Forall ("x", Exists ("y", pr "R" [v "x"; v "y"])))

(* ------------------------------------------------------------------ *)
(* Timing                                                              *)
(* ------------------------------------------------------------------ *)

exception Timeout

let with_timeout f =
  Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> raise Timeout));
  ignore (Unix.alarm timeout_s);
  match f () with
  | v -> ignore (Unix.alarm 0); Ok v
  | exception Timeout -> Error "timeout"
  | exception Stack_overflow -> ignore (Unix.alarm 0); Error "stack overflow"
  | exception e -> ignore (Unix.alarm 0); Error (Printexc.to_string e)

let time_solve solve f =
  let t0 = Unix.gettimeofday () in
  let r = with_timeout (fun () -> solve f) in
  (r, Unix.gettimeofday () -. t0)

(* ------------------------------------------------------------------ *)
(* Runner                                                              *)
(* ------------------------------------------------------------------ *)

type 'a family = {
  title : string;
  param : string;
  sizes : int list;
  reps : int;
  gen : int -> int -> 'a;
}

(* [solve] returns true for "sat" and false for "unsat" *)
let run_family ~sat_label solve fam =
  Printf.printf "\n== %s ==\n" fam.title;
  Printf.printf "%8s  %6s  %10s  %10s  %s\n" fam.param "runs" "mean (s)" "max (s)" "result";
  let rec go = function
    | [] -> ()
    | size :: rest ->
        let times = ref [] and sat = ref 0 and unsat = ref 0 and failed = ref None in
        for rep = 1 to fam.reps do
          if !failed = None then begin
            let f = fam.gen size rep in
            match time_solve solve f with
            | Ok true, t -> incr sat; times := t :: !times
            | Ok false, t -> incr unsat; times := t :: !times
            | Error e, t -> failed := Some e; times := t :: !times
          end
        done;
        let n = List.length !times in
        let mean = List.fold_left (+.) 0. !times /. float_of_int n in
        let mx = List.fold_left max 0. !times in
        let verdict =
          match !failed with
          | Some e -> e
          | None -> Printf.sprintf "%d %s, %d unsat" !sat sat_label !unsat in
        Printf.printf "%8d  %6d  %10.4f  %10.4f  %s\n%!" size n mean mx verdict;
        if !failed = None then go rest
        else Printf.printf "         (stopping this family)\n"
  in
  go fam.sizes

let solve_fol (levels, fm) = not (unsat levels fm)

let () =
  Printf.printf "dp benchmark, timeout %ds per instance\n" timeout_s;
  List.iter (run_family ~sat_label:"sat" dp) [
    { title = "chain: unit propagation only (unsat)";
      param = "n"; reps = 1; gen = chain;
      sizes = [5; 10; 20; 50; 100; 200; 500; 1000; 2000] };

    { title = "all sign combinations: pure resolution (unsat, 2^k clauses)";
      param = "k"; reps = 1; gen = all_signs;
      sizes = [2; 3; 4; 5; 6; 7; 8; 9; 10; 11] };

    { title = "random 3-SAT, ratio 2.0 (under-constrained, mostly sat)";
      param = "vars"; reps = 5; gen = random_3sat 2.0;
      sizes = [5; 10; 20; 40; 80; 160; 320] };

    { title = "random 3-SAT, ratio 4.26 (hardest region)";
      param = "vars"; reps = 5; gen = random_3sat 4.26;
      sizes = [5; 8; 10; 12; 15; 18; 20; 25; 30; 40] };

    { title = "pigeonhole: n+1 pigeons, n holes (unsat, hard for resolution)";
      param = "holes"; reps = 1; gen = pigeonhole;
      sizes = [1; 2; 3; 4; 5; 6; 7] };
  ];
  List.iter (run_family ~sat_label:"not refuted" solve_fol) [
    { title = "FOL chain: one instance, growing matrix (unsat)";
      param = "n"; reps = 1; gen = fol_chain;
      sizes = [5; 10; 20; 50; 100; 200; 500] };

    { title = "FOL unary function: n levels (unsat)";
      param = "depth"; reps = 1; gen = fol_depth;
      sizes = [1; 2; 4; 8; 16; 32; 64] };

    { title = "FOL transitivity: 3 variables, n^3 instances (unsat)";
      param = "consts"; reps = 1; gen = fol_transitive;
      sizes = [3; 4; 5; 6; 8; 10; 12] };

    { title = "FOL binary function: universe explosion (unsat)";
      param = "depth"; reps = 1; gen = fol_binary;
      sizes = [1; 2; 3; 4; 5] };

    { title = "FOL satisfiable, infinite universe";
      param = "levels"; reps = 1; gen = fol_no_proof;
      sizes = [1; 2; 4; 8; 16; 32; 64] };
  ]