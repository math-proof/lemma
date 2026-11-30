module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ} [CommSemiring R]
  (i : RothMvIndex m) :
-- imply
  rothMvHasse i (0 : MvPolynomial (Fin m) R) = 0 := by
-- proof
  simp [rothMvHasse]


-- created on 2026-10-21
-- updated on 2026-11-29
