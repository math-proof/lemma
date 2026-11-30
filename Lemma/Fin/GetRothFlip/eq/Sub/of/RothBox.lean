module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ}
-- given
  (r : Fin m → ℕ)
  (h : Fin m)
  (j : RothBox r) :
-- imply
  ((rothFlip r h j) h : ℕ) = r h - j h := by
-- proof
  simp [rothFlip]


-- created on 2026-10-21
-- updated on 2026-11-29
