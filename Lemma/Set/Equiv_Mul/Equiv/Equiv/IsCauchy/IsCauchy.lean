import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_3.Part5
open Chapter5.Sequence


/--
[Sequence.mul_equiv](https://github.com/teorth/analysis/blob/main/Analysis/Section_5_3.lean)
-/
@[path]
private lemma main
  {a b a' b' : ℕ → ℚ}
-- given
  (h₀ : (Chapter5.Sequence.ofNatFun a).IsCauchy)
  (h₁ : (Chapter5.Sequence.ofNatFun b').IsCauchy)
  (h₂ : Chapter5.Sequence.Equiv a a')
  (h₃ : Chapter5.Sequence.Equiv b b') :
-- imply
  Equiv (a * b) (a' * b') :=
-- proof
  Chapter5.Sequence.mul_equiv h₀ h₁ h₂ h₃


-- created on 2026-10-22
-- updated on 2026-12-17
