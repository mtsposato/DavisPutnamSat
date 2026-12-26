type ('a) formula  =
  | Bot
  | Atom of ('a)
  | Neg of ('a) formula
  | Conj of ('a) formula * ('a) formula
  | Disj of ('a) formula * ('a) formula
  | Imp of ('a) formula * ('a) formula
  | Bimp of ('a) formula * ('a) formula
  | Forall of string * ('a) formula
  | Exists of string * ('a) formula

type term = 
  | Const of string
  | Var of string
  | Fun of string * term list

type prop = P of string

type fol = Rel of string * term list





















(*
let rec substitute el1 el2 fm =
  match fm with
  | Atom(P s) -> if s = el1 then Atom(P el2) else Atom(P s)
  | Neg f -> Neg (substitute el1 el2 f)
  | Conj(f1,f2) -> Conj(substitute el1 el2 f1,substitute el1 el2 f2)
  | Disj(f1,f2) -> Disj(substitute el1 el2 f1,substitute el1 el2 f2)
  | Imp(f1,f2) -> Imp(substitute el1 el2 f1,substitute el1 el2 f2)
  | Bimp(f1,f2) -> Bimp(substitute el1 el2 f1,substitute el1 el2 f2)
  | _ -> fm

let rec substitute el1 el2 = function
  | Bot -> Bot
  | Atom(Rel(s, l)) -> Atom(Rel(s, List.map (term_substitute el1 el2) l))
  | Neg f -> Neg (substitute el1 el2 f)
  | Conj(f1,f2) -> Conj(substitute el1 el2 f1,substitute el1 el2 f2)
  | Disj(f1,f2) -> Disj(substitute el1 el2 f1,substitute el1 el2 f2)
  | Imp(f1,f2) -> Imp(substitute el1 el2 f1,substitute el1 el2 f2)
  | Bimp(f1,f2) -> Bimp(substitute el1 el2 f1,substitute el1 el2 f2)
  | Forall(s,f) -> (match el1 with
    | Var x -> if x = s then Forall(x,substitute el1 el2 f) else Forall(s,substitute el1 el2 f)
    | Fun _ -> Forall(s,substitute el1 el2 f))
  | Exists(s,f) -> 
    (match el1 with
    | Var x -> if x = s then Exists(x,substitute el1 el2 f) else Exists(s,substitute el1 el2 f)
    | Fun _ -> Exists(s,substitute el1 el2 f))
and term_substitute el1 el2 = function
  | Var x -> if Var x = el1 then el2 else Var x
  | Fun(s,l) -> Fun(s, List.map (term_substitute el1 el2) l)

*)