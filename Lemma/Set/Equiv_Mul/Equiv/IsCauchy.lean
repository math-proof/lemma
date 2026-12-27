import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_3.Part5
open Chapter5.Sequence


/--
[Sequence.mul_equiv_right](https://github.com/teorth/analysis/blob/main/Analysis/Section_5_3.lean)
-/
@[path]
private lemma main
  {b b' a : ℕ → ℚ}
-- given
  (h₀ : (Chapter5.Sequence.ofNatFun a).IsCauchy)
  (h₁ : Chapter5.Sequence.Equiv b b') :
-- imply
  Equiv (a * b) (a * b') :=
-- proof
  Chapter5.Sequence.mul_equiv_right a h₀ h₁


-- created on 2026-10-22
-- updated on 2026-12-17
