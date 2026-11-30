module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ} [CommRing R]
  {r : Fin m → ℕ}
-- given
  (c : RothCoeff r)
  (x : Fin m → R) :
-- imply
  rothHasseEval c 0 x = rothEval c x := by
-- proof
  simp [rothHasseEval, rothEval]


-- created on 2026-10-21
-- updated on 2026-11-29
