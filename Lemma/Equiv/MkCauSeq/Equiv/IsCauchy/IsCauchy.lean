import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_epilogue.Part5
open Chapter5.Real


/--
[Real.mk_eq_mk](https://github.com/teorth/analysis/blob/main/Analysis/Section_5_epilogue.lean)
-/
@[path]
private lemma main
  {a b : ℕ → ℚ}
-- given
  (h₀ : Chapter5.Sequence.IsCauchy a)
  (h₁ : Chapter5.Sequence.IsCauchy b)
  (h₂ : Chapter5.Sequence.Equiv a b) :
-- imply
  Real.mk h₀.CauSeq = Real.mk h₁.CauSeq :=
-- proof
  Chapter5.Real.mk_eq_mk h₀ h₁ h₂


-- created on 2026-10-22
-- updated on 2026-12-17
