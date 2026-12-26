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
  run "random formula" (fun () -> gen_formula 4) 1000