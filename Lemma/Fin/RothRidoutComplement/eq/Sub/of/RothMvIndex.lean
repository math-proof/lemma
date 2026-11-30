module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ}
  (r : Fin m → ℕ) (i : RothMvIndex m) (h : Fin m) :
-- imply
  rothRidoutComplement r i h = r h - i h := by
-- proof
  simp [rothRidoutComplement]


-- created on 2026-10-21
-- updated on 2026-11-29
