module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary


@[path]
private lemma main
  {m : ℕ}
  {r : Fin m → ℕ}
-- given
  (h : Fin m)
  (j : RothBox r) :
-- imply
  ((rothFlip r h j) h : ℕ) = r h - j h := by
-- proof
  simp [rothFlip]


-- created on 2026-10-21
-- updated on 2026-12-20
