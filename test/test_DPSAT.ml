open DPSAT.Formula
open DPSAT.Dp

let p = Atom (P "p")
let q = Atom (P "q")
let r = Atom (P "r")

let check name actual expected =
  if actual = expected then Printf.printf "ok   %s\n" name
  else (Printf.printf "FAIL %s\n" name; exit 1)

let () =
  check "empty set" (pos_neg_rule []) [];
  check "no pure literals"
    (pos_neg_rule [[p; q]; [Neg p; r]; [Neg q; Neg r]])
    [[p; q]; [Neg p; r]; [Neg q; Neg r]];
  check "pure positive literal removes its clause"
    (pos_neg_rule [[p; q]; [Neg p; q]; [Neg q; r]])
    [[p; q]; [Neg p; q]];
  check "pure negative literal removes its clause"
    (pos_neg_rule [[Neg p; q]; [p; Neg q]; [Neg r; q]])
    [[Neg p; q]; [p; Neg q]];
  check "all literals pure"
    (pos_neg_rule [[p; q]; [p; Neg r]])
    [];
  check "empty set"
    (atomic_formula_remove []) [];
  check "no literal appears in both polarities"
    (atomic_formula_remove [[p; q]; [p; r]])
    [[p; q]; [p; r]];
  check "clauses with p and Neg p are removed"
    (atomic_formula_remove [[p; q]; [Neg p; r]; [q; r]])
    [[q; r]];
  check "unit clauses p and Neg p"
    (atomic_formula_remove [[p]; [Neg p]])
    [[]];
  check "mixed"
    (atomic_formula_remove [[p; q]; [Neg p]; [r]])
    [[r];[q]];

  check "empty set"
    (one_literal_rule []) [];
  check "no unit clauses"
    (one_literal_rule [[p; q]; [Neg p; r]])
    [[p; q]; [Neg p; r]];
  check "unit removes clauses containing it and strips its negation"
    (one_literal_rule [[p]; [p; q]; [Neg p; r]])
    [[r]];
  check "unit removes clause containing it, others untouched"
    (one_literal_rule [[p]; [p; q]; [r; q]])
    [[r; q]];
  check "conflicting unit clauses"
    (one_literal_rule [[p]; [Neg p]])
    [[]];
  check "propagation creates new unit clauses"
    (one_literal_rule [[p]; [Neg p; q]; [Neg q; r]])
    [[q]; [Neg q; r]];
  check "conflict found through propagation"
    (one_literal_rule [[p]; [Neg p; q]; [Neg q]])
    [[q]; [Neg q]];
  check "single atom"
    (clauses p) [[p]];
  check "negated atom"
    (clauses (Neg p)) [[Neg p]];
  check "disjunction"
    (clauses (Disj(p, q))) [[p; q]];
  check "nested disjunction"
    (clauses (Disj(Disj(p, q), r))) [[p; q; r]];
  check "conjunction of atoms"
    (clauses (Conj(p, q))) [[q]; [p]];
  check "p and Neg p keeps both clauses"
    (clauses (Conj(p, Neg p))) [[Neg p]; [p]];
  check "left-nested conjunction"
    (clauses (Conj(Conj(p, q), r))) [[r]; [q]; [p]];
  check "right-nested conjunction"
    (clauses (Conj(p, Conj(q, r)))) [[r]; [q]; [p]];
  check "conjunction of disjunctions"
    (clauses (Conj(Disj(p, q), Disj(Neg p, r))))
    [[Neg p; r]; [p; q]];
  check "mixed unit and disjunction"
    (clauses (Conj(Disj(p, q), r))) [[r]; [p; q]];

  check "quantifiers are skipped"
    (clauses (Forall("x", Conj(p, q)))) [[q]; [p]];
  
  check "p and Neg p"
    (dp (Conj(p, Neg p))) false;
  check "tautology p or Neg p"
    (dp (Disj(p, Neg p))) true;
  check "pure literals only"
    (dp (Conj(Disj(p, q), Disj(p, Neg q)))) true;
  check "unit chain is satisfiable"
    (dp (Conj(Conj(p, Disj(Neg p, q)), Disj(Neg q, r)))) true;
  check "unit chain is unsat"
    (dp (Conj(Conj(Conj(p, Disj(Neg p, q)), Disj(Neg q, r)), Neg r))) false;
  check "implication: p and (p -> q) and Neg q is unsat"
    (dp (Conj(Conj(p, Imp(p, q)), Neg q))) false;
  check "all four sign combinations is unsat"
    (dp (Conj(Conj(Disj(p, q), Disj(Neg p, q)),
              Conj(Disj(p, Neg q), Disj(Neg p, Neg q))))) false;
  check "needs resolution: satisfiable"
    (dp (Conj(Conj(Disj(p, q), Disj(Neg p, q)), Disj(p, Neg q)))) true;


  
    (* ---- atomic_formula_remove ---- *)
  check "tautological clause is dropped"
    (atomic_formula_remove [[p; Neg p; q]; [r]])
    [[r]];
  check "duplicate literals in a resolvent are merged"
    (atomic_formula_remove [[p; q]; [Neg p; q]])
    [[q]];
  check "tautological resolvent is dropped"
    (atomic_formula_remove [[p; q]; [Neg p; Neg q]])
    [];
  check "resolvent literals are sorted"
    (atomic_formula_remove [[p; r; q]; [Neg p; q; r]])
    [[q; r]];
  check "p and Neg p with a longer clause: unit resolves into it"
    (atomic_formula_remove [[p]; [Neg p; q; r]])
    [[q; r]];

  (* ---- dp ---- *)
  check "tautological clause alongside a unit"
    (dp (Conj(Disj(p, Neg p), q))) true;
  check "unit clauses killing a disjunction is unsat"
    (dp (Conj(Disj(Disj(p, q), r), Conj(Neg p, Conj(Neg q, Neg r))))) false;
  check "satisfiable, no units and no pure literals"
    (dp (Conj(Conj(Disj(p, q), Disj(Neg p, r)), Disj(Neg q, Neg r)))) true;
  check "unsat, needs resolution (no units, no pure literals)"
    (dp (Conj(Conj(Conj(Conj(Disj(p, q), Disj(Neg p, r)), Disj(Neg q, r)),
                   Disj(Neg r, p)), Disj(Neg r, Neg p)))) false;
  check "clause order and literal order do not matter"
    (dp (Conj(Disj(q, p), Disj(Neg q, Neg p))))
    (dp (Conj(Disj(Neg p, Neg q), Disj(p, q))));
  check "unit after a clause it should simplify"
    (dp (Conj(Conj(Neg r, p), Disj(Neg p, r)))) false;