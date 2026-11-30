module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ} {P : MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
-- given
  (hP : rothDegreeBound P r) :
-- imply
  rothDegreeBound (-P) r := by
-- proof
  intro i hi h
  rw [MvPolynomial.support_neg] at hi
  apply hP i hi


-- created on 2026-10-21
-- updated on 2026-11-29
