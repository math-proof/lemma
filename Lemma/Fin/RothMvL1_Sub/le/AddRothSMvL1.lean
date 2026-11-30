module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Lemma.Fin.RothMvL1Add.le.AddRothSMvL1
public import Lemma.Fin.RothMvL1Neg.eq.RothMvL1
open MathlibExt.NumberTheory.RothAuxiliary
open Fin
public section


@[path]
private lemma main
  {m : ℕ}
  (P Q : MvPolynomial (Fin m) ℤ) :
-- imply
  rothMvL1 (P - Q) ≤ rothMvL1 P + rothMvL1 Q := by
-- proof
  rw [sub_eq_add_neg]
  simpa [RothMvL1Neg.eq.RothMvL1] using RothMvL1Add.le.AddRothSMvL1 P (-Q)


-- created on 2026-10-21
-- updated on 2026-11-29
