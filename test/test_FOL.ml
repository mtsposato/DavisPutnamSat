open DPSAT.Formula
open DPSAT.Dp

let names = ["p"; "q"; "r"; "s"]
let lit () =
  let a = Atom (P (List.nth names (Random.int (List.length names)))) in
  if Random.bool () then a else Neg a

(* ---- generators ---- *)

(* arbitrary formula, tests cnf + dp *)
let rec gen_formula d =
  if d = 0 || Random.int 4 = 0 then lit ()
  else match Random.int 4 with
    | 0 -> Neg (gen_formula (d - 1))
    | 1 -> Conj (gen_formula (d - 1), gen_formula (d - 1))
    | 2 -> Disj (gen_formula (d - 1), gen_formula (d - 1))
    | _ -> Imp (gen_formula (d - 1), gen_formula (d - 1))

(* random CNF, tests the resolution machinery *)
let gen_cnf () =
  let gen_clause () =
    let rec go n = if n = 1 then lit () else Disj (lit (), go (n - 1)) in
    go (1 + Random.int 3) in
  let rec go n = if n = 1 then gen_clause () else Conj (gen_clause (), go (n - 1)) in
  go (2 + Random.int 9)

(* ---- brute force ---- *)

let rec eval env = function
  | Atom (P s) -> List.assoc s env
  | Neg f -> not (eval env f)
  | Conj (a, b) -> eval env a && eval env b
  | Disj (a, b) -> eval env a || eval env b
  | Imp (a, b) -> not (eval env a) || eval env b
  | Bimp (a, b) -> eval env a = eval env b
  | Bot -> false
  | _ -> failwith "eval: unsupported formula"

let all_envs =
  List.init (1 lsl List.length names) (fun mask ->
    List.mapi (fun i n -> (n, mask land (1 lsl i) <> 0)) names)

let brute_sat f = List.exists (fun env -> eval env f) all_envs

let rec show = function
  | Atom (P s) -> s
  | Neg f -> "~" ^ show f
  | Conj (a, b) -> "(" ^ show a ^ " & " ^ show b ^ ")"
  | Disj (a, b) -> "(" ^ show a ^ " | " ^ show b ^ ")"
  | Imp (a, b) -> "(" ^ show a ^ " -> " ^ show b ^ ")"
  | _ -> "?"

(* ---- FOL generators ---- *)

let pick l = List.nth l (Random.int (List.length l))

(* literal over unary P, Q and binary R, using only variables in scope *)
let fol_lit vars =
  let t () = Var (pick vars) in
  let a = match Random.int 3 with
    | 0 -> Atom (Rel ("P", [t ()]))
    | 1 -> Atom (Rel ("Q", [t ()]))
    | _ -> Atom (Rel ("R", [t (); t ()])) in
  if Random.bool () then a else Neg a

let rec gen_matrix vars d =
  if d = 0 || Random.int 4 = 0 then fol_lit vars
  else
    let sub_f () = gen_matrix vars (d - 1) in
    match Random.int 4 with
    | 0 -> Neg (sub_f ())
    | 1 -> Conj (sub_f (), sub_f ())
    | 2 -> Disj (sub_f (), sub_f ())
    | _ -> Imp (sub_f (), sub_f ())

let quantify prefix matrix =
  List.fold_right (fun (is_forall, x) f ->
    if is_forall then Forall (x, f) else Exists (x, f)) prefix matrix

(* exists* forall*: skolemizes to constants only, so H0 is the whole universe *)
let gen_ea () =
  let ex = pick [[]; ["x"]; ["x"; "y"]] in
  let all = pick [["z"]; ["z"; "w"]] in
  let prefix =
    List.map (fun x -> (false, x)) ex @ List.map (fun x -> (true, x)) all in
  quantify prefix (gen_matrix (ex @ all) 3)

(* any prefix of 1 to 3 quantifiers: this creates skolem functions *)
let gen_prenex () =
  let vars = pick [["x"]; ["x"; "y"]; ["x"; "y"; "z"]] in
  let prefix = List.map (fun x -> (Random.bool (), x)) vars in
  quantify prefix (gen_matrix vars 3)

(* quantifiers anywhere, at most 3, all with different names *)
let gen_nested () =
  let count = ref 0 in
  let rec go vars d =
    if !count < 3 && (vars = [] || Random.int 4 = 0) then begin
      incr count;
      let x = "x" ^ string_of_int !count in
      let body = go (x :: vars) d in
      if Random.bool () then Forall (x, body) else Exists (x, body)
    end
    else if d = 0 then fol_lit vars
    else match Random.int 4 with
      | 0 -> Neg (go vars (d - 1))
      | 1 -> let a = go vars (d - 1) in Conj (a, go vars (d - 1))
      | 2 -> let a = go vars (d - 1) in Disj (a, go vars (d - 1))
      | _ -> let a = go vars (d - 1) in Imp (a, go vars (d - 1)) in
  go [] 3

(* ---- FOL brute force ---- *)

(* a model has domain {0..n-1}; each relation is a bit mask *)
type model = { n : int; p : int; q : int; r : int }

let bit mask i = mask land (1 lsl i) <> 0

let rec eval_fol m env f =
  let value = function
    | Var x -> List.assoc x env
    | _ -> failwith "eval_fol: variables only" in
  let domain = List.init m.n Fun.id in
  match f with
  | Atom (Rel ("P", [t])) -> bit m.p (value t)
  | Atom (Rel ("Q", [t])) -> bit m.q (value t)
  | Atom (Rel ("R", [t; u])) -> bit m.r (value t * m.n + value u)
  | Neg g -> not (eval_fol m env g)
  | Conj (a, b) -> eval_fol m env a && eval_fol m env b
  | Disj (a, b) -> eval_fol m env a || eval_fol m env b
  | Imp (a, b) -> not (eval_fol m env a) || eval_fol m env b
  | Forall (x, g) -> List.for_all (fun d -> eval_fol m ((x, d) :: env) g) domain
  | Exists (x, g) -> List.exists (fun d -> eval_fol m ((x, d) :: env) g) domain
  | _ -> failwith "eval_fol: unsupported formula"

(* all models with 1 or 2 elements *)
let all_models =
  List.concat_map (fun n ->
    let masks bits = List.init (1 lsl bits) Fun.id in
    List.concat_map (fun p ->
      List.concat_map (fun q ->
        List.map (fun r -> { n; p; q; r }) (masks (n * n)))
        (masks n))
      (masks n))
    [1; 2]

let small_model f = List.exists (fun m -> eval_fol m [] f) all_models

let rec show_fol = function
  | Atom (Rel (s, l)) ->
      let term = function Var x -> x | _ -> "?" in
      s ^ "(" ^ String.concat "," (List.map term l) ^ ")"
  | Neg f -> "~" ^ show_fol f
  | Conj (a, b) -> "(" ^ show_fol a ^ " & " ^ show_fol b ^ ")"
  | Disj (a, b) -> "(" ^ show_fol a ^ " | " ^ show_fol b ^ ")"
  | Imp (a, b) -> "(" ^ show_fol a ^ " -> " ^ show_fol b ^ ")"
  | Forall (x, f) -> "(forall " ^ x ^ ". " ^ show_fol f ^ ")"
  | Exists (x, f) -> "(exists " ^ x ^ ". " ^ show_fol f ^ ")"
  | _ -> "?"

(* ---- runner ---- *)

let run name gen n =
  let failures = ref 0 in
  for i = 1 to n do
    let f = gen () in
    let expected = brute_sat f in
    let got =
      try Ok (dp f) with e -> Error (Printexc.to_string e) in
    match got with
    | Ok b when b = expected -> ()
    | Ok b ->
        incr failures;
        if !failures <= 5 then
          Printf.printf "FAIL %s #%d: dp=%b, brute=%b\n  %s\n"
            name i b expected (show f)
    | Error msg ->
        incr failures;
        if !failures <= 5 then
          Printf.printf "EXN  %s #%d: %s\n  %s\n" name i msg (show f)
  done;
  Printf.printf "%s: %d/%d passed\n" name (n - !failures) n;
  if !failures > 0 then exit 1

(* exact = true:  unsat must agree with brute force in both directions.
   exact = false: only soundness, unsat must never refute a formula
                  that has a small model. *)
let run_fol name ~exact ~levels gen n =
  let failures = ref 0 and refuted = ref 0 in
  for i = 1 to n do
    let f = gen () in
    let has_model = small_model f in
    let report msg =
      incr failures;
      if !failures <= 5 then
        Printf.printf "FAIL %s #%d: %s\n  %s\n" name i msg (show_fol f) in
    match unsat levels f with
    | true ->
        incr refuted;
        if has_model then report "unsat=true, but it has a model"
    | false ->
        if exact && not has_model then report "unsat=false, but it has no model"
    | exception e -> report (Printexc.to_string e)
  done;
  Printf.printf "%s: %d/%d passed (%d refuted)\n"
    name (n - !failures) n !refuted;
  if !failures > 0 then exit 1

(* sanity check: cnf must preserve meaning, so a failure in dp can be
   blamed on cnf or on the resolution code *)
let check_cnf n =
  for i = 1 to n do
    let f = gen_formula 4 in
    let c = cnf f in
    if not (List.for_all (fun env -> eval env f = eval env c) all_envs) then begin
      Printf.printf "FAIL cnf #%d changes meaning:\n  %s\n" i (show f);
      exit 1
    end
  done;
  Printf.printf "cnf equivalence: %d/%d passed\n" n n

let () =
  Random.init 42;
  check_cnf 500;
  run "random cnf" gen_cnf 2000;
  run "random formula" (fun () -> gen_formula 4) 1000;
  run_fol "fol exists-forall" ~exact:true ~levels:1 gen_ea 1000;
  run_fol "fol prenex" ~exact:false ~levels:2 gen_prenex 500;
  run_fol "fol nested" ~exact:false ~levels:2 gen_nested 500