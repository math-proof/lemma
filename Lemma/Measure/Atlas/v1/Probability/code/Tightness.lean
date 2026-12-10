module
public import Initialize.Tactic.Attr.Basic
public import Def.Probability.Tightness
open MeasureTheory Set MeasureTheory.Measure


/--
[IsTightFamilyReal.isTightFamily](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/Tightness.lean)
-/
@[path]
private lemma main
  {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
-- given
  (h : IsTightFamilyReal μ) :
-- imply
  IsTightFamily μ := by
-- proof
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  exact ⟨Set.Icc (-M) M, isCompact_Icc, hM⟩

/--
[IsTightFamily.isTightFamilyReal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/Tightness.lean)
-/
@[path]
private lemma isTightFamilyReal
  {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
-- given
  (h : IsTightFamily μ) :
-- imply
  IsTightFamilyReal μ := by
-- proof
  intro ε hε
  obtain ⟨K, hK_compact, hK_meas⟩ := h ε hε
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK_compact.isBounded
  refine ⟨r, fun i => ?_⟩
  calc
    _ ≤ μ i K := hK_meas i
    _ ≤ μ i (Set.Icc (-r) r) := by
      rw [← Real.closedBall_zero_eq_Icc]
      exact measure_mono hr


-- created on 2026-10-23
-- updated on 2026-12-10
