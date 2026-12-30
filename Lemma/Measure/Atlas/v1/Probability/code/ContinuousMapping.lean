module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Probability.ContinuousMapping
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology BoundedContinuousFunction
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[continuous_mapping](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/ContinuousMapping.lean)
-/
@[path]
private lemma main
  {μs : ℕ → Measure ℝ}
  [∀ n, IsProbabilityMeasure (μs n)]
  {μ : Measure ℝ}
  [IsProbabilityMeasure μ]
  {g : ℝ → ℝ}
-- given
  (hg_meas : Measurable g)
  (hg_ae : μ {x | ¬ContinuousAt g x} = 0)
  (hconv : WeakConvergenceMeasures μs μ) :
-- imply
  WeakConvergenceMeasures (fun n ↦ (μs n).map g) (μ.map g) := by
-- proof
  haveI : ∀ n, IsProbabilityMeasure ((μs n).map g) := fun _ ↦ inferInstance
  haveI : IsProbabilityMeasure (μ.map g) := inferInstance
  let pμs : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨μs n, inferInstance⟩
  let pμ : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  have htendsto_orig : Tendsto pμs atTop (𝓝 pμ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    change Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) atTop (𝓝 (∫ x, f x ∂μ))
    exact hconv f
  have h_open_orig : ∀ G : Set ℝ, IsOpen G →
    μ G ≤ atTop.liminf (fun i ↦ μs i G) :=
    fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto htendsto_orig hG
  have h_open_push : ∀ O : Set ℝ, IsOpen O →
    (μ.map g) O ≤ atTop.liminf (fun i ↦ ((μs i).map g) O) := by
    intro O hO
    rw [Measure.map_apply hg_meas hO.measurableSet]
    have h_eq : μ (g ⁻¹' O) = μ (interior (g ⁻¹' O)) := by
      apply le_antisymm
      ·
        have hsub : g ⁻¹' O \ interior (g ⁻¹' O) ⊆ {x | ¬ContinuousAt g x} := by
          intro x ⟨hx1, hx2⟩ hcont
          exact hx2 (mem_interior_iff_mem_nhds.mpr (hcont.preimage_mem_nhds (hO.mem_nhds hx1)))
        have h0 : μ (g ⁻¹' O \ interior (g ⁻¹' O)) = 0 :=
          le_antisymm ((measure_mono hsub).trans (le_of_eq hg_ae)) bot_le
        calc μ (g ⁻¹' O)
          = μ (interior (g ⁻¹' O) ∪ (g ⁻¹' O \ interior (g ⁻¹' O))) :=
            by rw [union_sdiff_cancel interior_subset]
          _ ≤ μ (interior (g ⁻¹' O)) + μ (g ⁻¹' O \ interior (g ⁻¹' O)) :=
            measure_union_le _ _
          _ = μ (interior (g ⁻¹' O)) := by rw [h0, add_zero]
      · exact measure_mono interior_subset
    rw [h_eq]
    calc μ (interior (g ⁻¹' O))
      ≤ atTop.liminf (fun i ↦ μs i (interior (g ⁻¹' O))) :=
        h_open_orig _ isOpen_interior
      _ ≤ atTop.liminf (fun i ↦ μs i (g ⁻¹' O)) :=
        liminf_le_liminf (Eventually.of_forall (fun i ↦ measure_mono interior_subset))
      _ = atTop.liminf (fun i ↦ ((μs i).map g) O) := by
        congr 1; ext i; rw [Measure.map_apply hg_meas hO.measurableSet]
  let pμs_push : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨(μs n).map g, inferInstance⟩
  let pμ_push : ProbabilityMeasure ℝ := ⟨μ.map g, inferInstance⟩
  have htendsto_push : Tendsto pμs_push atTop (𝓝 pμ_push) := by
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    exact h_open_push
  intro f
  have := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp htendsto_push) f
  change Tendsto (fun i ↦ ∫ x, f x ∂((μs i).map g)) atTop (𝓝 (∫ x, f x ∂(μ.map g)))
  exact this


-- created on 2026-10-23
-- updated on 2026-12-30