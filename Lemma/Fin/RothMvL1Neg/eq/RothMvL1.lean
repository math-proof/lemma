module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ}
  (P : MvPolynomial (Fin m) ℤ) :
-- imply
  rothMvL1 (-P) = rothMvL1 P := by
-- proof
  classical
  unfold rothMvL1 rothFinsuppL1
  rw [show (-P).coeff = -P.coeff from rfl, Finsupp.support_neg]
  congr with a
  exact Int.natAbs_neg _


-- created on 2026-10-21
-- updated on 2026-11-29
