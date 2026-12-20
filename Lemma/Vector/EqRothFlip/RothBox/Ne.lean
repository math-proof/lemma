module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary


@[path]
private lemma main
  {m : ℕ}
  {r : Fin m → ℕ}
  {h k : Fin m}
-- given
  (h₀ : k ≠ h)
  (j : RothBox r) :
-- imply
  rothFlip r h j k = j k := by
-- proof
  simp [rothFlip, h₀]


-- created on 2026-10-21
-- updated on 2026-12-20
