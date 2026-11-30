module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ} {P Q : MvPolynomial (Fin m) ℤ} {r : Fin m → ℕ}
-- given
  (hP : rothDegreeBound P r)
  (hQ : rothDegreeBound Q r) :
-- imply
  rothDegreeBound (P + Q) r := by
-- proof
  intro i hi h
  obtain hiP | hiQ := Finset.mem_union.mp (MvPolynomial.support_add hi)
  · exact hP i hiP h
  · exact hQ i hiQ h


-- created on 2026-10-21
-- updated on 2026-11-29
