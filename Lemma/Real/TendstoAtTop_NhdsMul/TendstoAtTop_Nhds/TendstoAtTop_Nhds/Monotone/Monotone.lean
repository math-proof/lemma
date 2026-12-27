import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Notation.Part4
import Notation.Analysis.Real.Numbers
open Filter ENNReal


/--
[ENNReal.upward_continuous](https://github.com/teorth/analysis/blob/main/Analysis/MeasureTheory/Notation.lean)
-/
@[path]
private lemma main
  {x y : ℕ → ℝ₊}
  {x₀ y₀ : ℝ₊}
-- given
  (h₀ : Monotone x)
  (h₁ : Monotone y)
  (h₂ : atTop.Tendsto x (nhds x₀))
  (h₃ : atTop.Tendsto y (nhds y₀)) :
-- imply
  atTop.Tendsto (fun n ↦ x n * y n) (nhds (x₀ * y₀)) :=
-- proof
  ENNReal.upward_continuous h₀ h₁ h₂ h₃


-- created on 2026-10-22
-- updated on 2026-12-17
