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
  (r : Fin m → ℕ) :
-- imply
  Fintype.card (RothBox r) = ∏ h, (r h + 1) := by
-- proof
  simp [RothBox, Fintype.card_pi]


-- created on 2026-10-21
-- updated on 2026-11-29
