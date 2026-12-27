import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_3.Part4
open Chapter5.Sequence


/--
[Sequence.add_equiv](https://github.com/teorth/analysis/blob/main/Analysis/Section_5_3.lean)
-/
@[path]
private lemma main
  {a b a' b' : ℕ → ℚ}
-- given
  (h₀ : Chapter5.Sequence.Equiv a a')
  (h₁ : Chapter5.Sequence.Equiv b b') :
-- imply
  Equiv (a + b) (a' + b') :=
-- proof
  Chapter5.Sequence.add_equiv h₀ h₁


-- created on 2026-10-22
-- updated on 2026-12-17
