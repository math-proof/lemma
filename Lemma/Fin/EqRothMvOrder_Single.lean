module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ}
  (h : Fin m) (n : ℕ) :
-- imply
  rothMvOrder (Finsupp.single h n) = n := by
-- proof
  simp [rothMvOrder]


-- created on 2026-10-21
-- updated on 2026-11-29
