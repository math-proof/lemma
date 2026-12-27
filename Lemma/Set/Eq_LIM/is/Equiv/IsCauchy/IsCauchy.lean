import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.Section_5_3.Part4
open Chapter5.Real


/--
[Real.LIM_eq_LIM](https://github.com/teorth/analysis/blob/main/Analysis/Section_5_3.lean)
-/
@[path]
private lemma main
  {a b : ℕ → ℚ}
-- given
  (h₀ : (Chapter5.Sequence.ofNatFun a).IsCauchy)
  (h₁ : (Chapter5.Sequence.ofNatFun b).IsCauchy) :
-- imply
  Chapter5.LIM a = Chapter5.LIM b ↔ Chapter5.Sequence.Equiv a b :=
-- proof
  Chapter5.Real.LIM_eq_LIM h₀ h₁


-- created on 2026-10-22
-- updated on 2026-12-17
