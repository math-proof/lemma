import Mathlib
import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.SpecialFunctions.Log.Integral


/--
[Integral](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Log/Integral.lean)
-/
@[path]
private lemma logarithmicIntegral_zero_eq_lemma
-- given
  (hx : 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≠ (1 : ℝ)) :
-- imply
  Real.logarithmicIntegral ⟨(0 : ℝ), hx⟩ = 0 := by
-- proof
  sorry
private lemma logarithmicIntegral_of_lt_one_eq_lemma
-- given
  (x : Real.LogarithmicIntegralDomain)
  (hx : x.val < 1) :
-- imply
  Real.logarithmicIntegral x = ∫ t in (0 : ℝ)..x.val, (Real.log t)⁻¹ := by
-- proof
  sorry
private lemma logarithmicIntegral_of_one_lt_eq_lemma
-- given
  (x : Real.LogarithmicIntegralDomain)
  (hx : 1 < x.val) :
-- imply
  Real.logarithmicIntegral x =
    (∫ u in (0 : ℝ)..(1 : ℝ), ((Real.log (1 - u))⁻¹ + (Real.log (1 + u))⁻¹)) +
      ∫ t in (2 : ℝ)..x.val, (Real.log t)⁻¹ := by
-- proof
  sorry


-- created on 2020-06-09
-- updated on 2026-10-26
