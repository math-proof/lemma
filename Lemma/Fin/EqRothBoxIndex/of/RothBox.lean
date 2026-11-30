module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ} {r : Fin m → ℕ}
-- given
  (j : RothBox r)
  (h : Fin m) :
-- imply
  rothBoxIndex j h = j h := by
-- proof
  simp [rothBoxIndex]


-- created on 2026-10-21
-- updated on 2026-11-29
