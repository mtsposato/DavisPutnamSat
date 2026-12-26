# Davis Putnam SAT

This repo is a OCaml implementation of the Davis-Putnam procedure as described in the original paper.

The paper is Martin Davis and Hilary Putnam, *A Computing Procedure for Quantification Theory*, Journal of the ACM, 1960.

## How it works

For propositional formulas, `dp` converts the input to clauses and applies the three rules of the procedure:

1. **One-literal rule:** a clause with a single literal fixes that literal, and the clause set is simplified accordingly.
2. **Affirmative-negative rule:** clauses containing a pure literal can be removed.
3. **Elimination of atomic formulas:** an atom occurring with both signs is eliminated by combining the clauses that contain it.

This is **DP, not DPLL**: it eliminates atoms instead of splitting on them and backtracking, so the number of clauses can grow exponentially.

For first-order formulas, `unsat`:

1. Skolemizes the formula.
2. Builds the Herbrand universe level by level.
3. Instantiates the matrix with the terms of each level.
4. Passes the ground instances to `dp`.

## Usage

`dp` returns `true` if a propositional formula is satisfiable:

```ocaml
open DPSAT.Formula
open DPSAT.Dp

let p = Atom (P "p")
let sat = dp (Conj (p, Neg p))   (* false *)
```

`unsat max_levels` returns `true` if a first-order formula is refuted within that many levels. To prove a formula valid, refute its negation:

```ocaml
(* (forall x. P(x)) -> P(a) *)
let fm =
  Imp (Forall ("x", Atom (Rel ("P", [Var "x"]))),
       Atom (Rel ("P", [Const "a"])))

let valid = unsat 3 (Neg fm)     (* true *)
```

## Build, test and benchmark

```sh
dune build
dune test
dune exec bench/bench.exe
```

The benchmark needs the `unix` library and stops each family at its first timeout (10 s per instance).