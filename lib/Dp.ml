open Formula

(*only valid for Prenex CNF sub*)
let rec remove el = function
    | h::t -> if h = el then (remove el t) else h::(remove el t)
    | [] -> []

let rec add el set =
    if List.mem el set then set else el::set 

let set l =
    let rec aux l acc =
        match l with
        | h::t -> aux t (add h acc)
        | [] -> acc in
    aux l []

let rec sub fm t1 t2 =
    match fm with
    | Bot -> Bot
    | Atom(Rel(s, l)) -> Atom(Rel(s, List.map (fun x -> term_sub x t1 t2 ) l))
    | Neg f -> Neg (sub f t1 t2)
    | Conj(f1, f2) -> Conj(sub f1 t1 t2, sub f2 t1 t2)
    | Disj(f1, f2) -> Disj(sub f1 t1 t2, sub f2 t1 t2)
    | Forall(x, f) -> Forall(x, sub f t1 t2)
    | Exists(x, f) -> Exists(x, sub f t1 t2)
    | _ -> fm
and term_sub t t1 t2 =
    match t with
    | Const x -> if Const x = t1 then t2 else Const x
    | Var x -> if Var x = t1 then t2 else Var x
    | Fun(s, l) -> Fun(s, List.map(fun x -> term_sub x t1 t2) l)

let fun_or_const n nl =
    if nl = [] then 
        Const (string_of_int n)
    else 
        Fun ("f"^string_of_int n, nl)

let remove_exists fm =
    let rec aux fm n nl =
        match fm with
        | Forall(x,fm') -> Forall(x, aux fm' n ((Var x)::nl))
        | Exists(x,fm') -> 
            sub (aux fm' (n+1) nl) (Var x) (fun_or_const n nl) 
        | _ -> fm in
    aux fm 0 []
let a = 
    Forall("x1", Exists("x2", Exists("x3", Forall("x4", Exists("x5", 
    Atom(Rel("P",[Var"x1";Var"x2";Var"x3";Var"x4";Var"x5"])))))))

let b = Exists("x1", Forall("x2", Atom(Rel("P", [Var"x1";Var"x2"]))))

let rec nnf fm =
    match fm with
    | Conj (f1, f2) -> Conj(nnf f1, nnf f2)
    | Disj (f1, f2) -> Disj(nnf f1, nnf f2)
    | Imp (f1,f2) -> Disj( nnf (Neg f1), nnf f2)
    | Bimp (f1, f2) -> Disj(Conj(nnf f1,nnf f2),Conj(nnf(Neg f1),nnf(Neg f2)))
    | Neg(Neg(f1)) -> nnf f1
    | Neg(Conj(f1, f2)) -> Disj(nnf (Neg(f1)), nnf (Neg(f2)))
    | Neg(Disj(f1, f2)) -> Conj(nnf (Neg(f1)), nnf (Neg(f2)))
    | Neg(Imp(f1, f2)) -> Conj(nnf f1, nnf (Neg f2))
    | Neg(Bimp(f1, f2)) -> Disj(Conj(nnf f1,nnf(Neg f2)),Conj(nnf(Neg f1),nnf f2))
    | Forall(x,f) -> Forall(x,nnf f)
    | Exists(x,f) -> Exists(x,nnf f)
    | Neg(Forall(x, f))-> Exists(x, nnf (Neg f))
    | Neg(Exists(x, f))-> Forall(x, nnf (Neg f))
    | _ -> fm

let rec dnf fm =
    match fm with
    | Conj(f1, f2) -> distruib (Conj(dnf f1, dnf f2))
    | Disj(f1, f2) -> Disj(dnf f1, dnf f2)
    | Forall(x, f) -> Forall(x, dnf f)
    | Exists(x, f) -> Exists(x, dnf f)
    | _ -> fm
and distruib fm =
    match  fm  with
    | Conj(f1, Disj(f2, f3)) -> Disj(distruib (Conj(f1, f2)), distruib (Conj(f1, f3)))
    | Conj(Disj(f1, f2), f3) -> Disj(distruib (Conj(f1, f3)), distruib (Conj(f2, f3)))
    | _ -> fm

let cnf fm = nnf (Neg (dnf (nnf (Neg fm))))

let remove_duplicates l =
    let rec aux l' acc =
        match l' with
        | [] -> acc
        | h::t -> if List.mem h acc then aux t acc else aux t (h::acc) in 
    aux l []


let rec q_list = function
        | Conj (f1, f2) | Disj (f1, f2) -> (q_list f1)@(q_list f2)
        | Forall(x,f) -> [Forall(x,Bot)] @ q_list f 
        | Exists(x,f) -> [Exists(x,Bot)] @ q_list f
        | Neg _ | Atom _ | Bot -> [] 
        | _ -> failwith "Invaild parsing"

let rec bound = function
    | Exists(x, f) | Forall(x, f) -> x :: (bound f)
    | Conj(f1, f2) | Disj(f1,f2) -> bound f1 @ bound f2
    | Neg f -> bound f
    | _ -> []

let rec rename_vars fm qlist =
    match fm with
    | Forall(x, f) when List.mem x qlist ->
        Forall(x^"'", 
            rename_vars (sub f (Var x) (Var (x^"'")))((x^"'")::qlist)
        )
    | Forall(x, f) -> Forall(x, rename_vars f (x::qlist))
    | Exists(x,f) when List.mem x qlist ->
        Exists(x^"'", 
            rename_vars (sub f (Var x) (Var (x^"'")))((x^"'")::qlist)
        )
    | Exists(x, f) -> Exists(x, rename_vars f (x::qlist))
    | Neg f -> Neg (rename_vars f qlist)
     | Conj(f1, f2) ->
        let g1 = rename_vars f1 qlist in
        Conj(g1, rename_vars f2 (bound g1 @ qlist))
    | Disj(f1, f2) ->
        let g1 = rename_vars f1 qlist in
        Disj(g1, rename_vars f2 (bound g1 @ qlist))
    | _ -> fm

let pull_quants fm =

    let rec remove_q fm =
        match fm with
        | Conj (f1, f2) -> Conj(remove_q f1, remove_q f2)
        | Disj (f1, f2) -> Disj(remove_q f1, remove_q f2)
        | Neg f -> Neg(remove_q f)
        | Forall(_, f) | Exists (_, f)-> remove_q f
        | _ -> fm in
    let raw_f = remove_q fm in

    let rec gen_fm fm = function
        | [] -> fm
        | Forall(x,_)::t -> Forall(x, gen_fm fm t)
        | Exists(x,_)::t -> Exists(x, gen_fm fm t) 
        | _ -> failwith "Invalid q_list" in
    gen_fm raw_f (q_list fm)

let prenex fm = cnf (pull_quants (rename_vars (nnf fm) []))
let skolemize fm = remove_exists (prenex fm)

let rec vars_matrix = function
    | Forall(x, f) | Exists(x, f) -> 
        let vars, f' = vars_matrix f in
        (x::vars, f')
    | fm -> ([], fm)

let rec ground_universe = function
    | Forall(_, f) | Exists(_, f) | Neg f ->
        ground_universe f
    | Conj(f1, f2) | Disj(f1,f2) ->
        let funcs, constants = ground_universe f1 in 
        let funcs', constants' = ground_universe f2 in
        (funcs@funcs', constants@constants')
    | Atom(Rel(_, l)) -> ground_elements l
    | _ -> failwith "Formula not in cnf"

and ground_elements = function
    | Var x::t -> ground_elements t
    | Const s::t -> 
        let funcs, constants = ground_elements t in
        (funcs, (Const s)::constants) 
    | Fun (s, l)::t -> 
        let funcs, constants = ground_elements t in 
        let funcs', constants' = ground_elements l in
        ((s, List.length l)::funcs@funcs', constants@constants')
    | [] -> ([], [])


let rec tuples k terms =
    if k = 0 then [[]]
    else
        List.concat_map (fun x ->
            List.map (fun rest -> x :: rest) (tuples (k-1) terms)
        ) terms

let next_level funs h =
    let apply (s, k) =
        List.map (fun args -> Fun(s, args)) (tuples k h) in
    set (h @ List.concat_map apply funs)


let universes fm =
    let funs, consts = ground_universe fm in
    let h0 =
        match set consts with
        | [] -> [Const "c"]
        | l -> l in
    Seq.iterate (next_level (set funs)) h0

let clauses fm = 
    let rec aux fm' acc = 
        match fm' with
        | Conj(f1,f2) -> aux f2 ((aux f1 acc))
        | Exists(x,f) | Forall(x, f)  -> aux f acc
        | f -> (aux' f)::acc
    and aux' fm = 
        match fm with
        | Disj(f1, f2) -> aux' f1 @ aux' f2 
        | _ -> [fm]
    in 
    aux fm []

let atom_neg = function
    | Atom v -> Neg(Atom v)
    | Neg(Atom v) -> Atom v
    | _ -> failwith "Not an atom"
    
let atoms l = set (List.flatten l)
let contradiction l =
    List.filter(fun x -> 
        List.mem (atom_neg x) l
    ) l <> []

let rec self_contradictory = function
    | ([a]::t) as l when List.mem [atom_neg a] l -> true
    | ([a]::t) -> self_contradictory t
    | _::t -> self_contradictory t
    | [] -> false

let rec one_literal_rule = function
    | ([a]::t) as l ->
        List.filter_map (fun clause ->
            if List.mem a clause then None
            else if List.mem (atom_neg a) clause then Some (remove (atom_neg a) clause)
            else Some clause
            ) l
    | h::t -> h::one_literal_rule t 
    | [] ->  []

let pos_neg_rule l =
    let lits = atoms l in
    let pos, _ = List.partition (fun x -> not (List.mem (atom_neg x) lits)) lits in
    List.filter (fun clause -> 
      not (List.exists (fun x -> List.mem x pos) clause )) l


let rec clausify = function
    | h::t when List.mem h t -> clausify t
    | h::t -> h::(clausify t)
    | [] -> []

let cartesian_product l1 l2 = 
    List.concat_map (fun x -> List.map (fun y -> [x;y]) l2) l1

let factorize el clauses =
    let rec aux l pos neg acc =
        match l with
        | h::t when List.mem el h && List.mem (atom_neg el) h -> aux t pos neg acc
        | h::t when List.mem el h ->
            let h' = remove el h in
            aux t (h' :: pos) neg acc
        | h::t when List.mem (atom_neg el) h ->
            let h' = remove (atom_neg el) h in
            aux t pos (h' :: neg) acc
        | h::t -> aux t pos neg (h::acc)
        | [] ->             
            let prod = List.filter (fun x -> not (contradiction x)) (List.concat_map (fun a -> List.map (fun b -> clausify(a @ b) ) neg) pos) |> clausify
            |> List.map (fun x -> List.sort compare x)  in
            clausify (prod@(List.map (fun x -> List.sort compare x) acc))
        in
     set (aux clauses [] [] [])
     

let atomic_formula_remove clauses =
    let lits = atoms clauses in
    let both_pos_neg = List.filter (fun lit ->
      List.mem (atom_neg lit) lits
    ) lits in

    match both_pos_neg with
    | h::_ -> 
        factorize h clauses
    | [] -> clauses

let clause_both_pos_neg = function
    | el::el'::[] when el = (atom_neg el') -> true
    | _ -> false


let all_atoms_both_pos_neg clauses =
    let lits = atoms clauses in
    let both_pos_neg = List.filter (fun lit ->
      List.mem (atom_neg lit) lits
    ) lits in
    List.sort compare lits = List.sort compare both_pos_neg

let dp f = 
  let cf = clauses (cnf f) in


  let rec aux cls =
    if cls = [] then true 
    else
        let cls = List.sort (fun x y -> List.length x - List.length y) cls in 
        if self_contradictory cls then false 
    else
        let u = one_literal_rule cls in
        if u <> cls then aux u else
        let u' = pos_neg_rule u in
        if u' = [] then true else
        let u' = List.sort (fun x y -> List.length x - List.length y) u in
        let next = atomic_formula_remove u' in
        if List.for_all clause_both_pos_neg next then 
            true
        else
            if next = cls then false else aux next in
  aux cf


let instance matrix vars terms =
    List.fold_left2 (fun f x t -> sub f (Var x) t) matrix vars terms

let ground matrix vars h =
    match List.map (instance matrix vars) (tuples (List.length vars) h) with
    | first :: rest -> List.fold_left (fun a b -> Conj(a, b)) first rest
    | [] -> failwith "Empty universe"

let unsat max_levels fm =
    let sk = skolemize fm in
    let vars, matrix = vars_matrix sk in
    universes sk
    |> Seq.take max_levels
    |> Seq.exists (fun h -> not (dp (ground matrix vars h)))


let valid_prop (fm : prop formula) = not (dp (Neg fm))

let valid_fol (fm : fol formula) = unsat 3 (Neg fm)