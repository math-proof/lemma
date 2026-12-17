import Initialize.Tactic.Attr.Basic
import Structure.AlgebraicCurve_Place
import Mathlib
open AlgebraicCurve Set Valuation
open scoped Manifold ContDiff Topology


/--
[AlgebraicCurve_Place_analyticCoord_of_center](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgebraicCurve_Place_analyticCoord_of_center.lean)
-/

private lemma analyticAt_coordChange
  [Field F]
  [Algebra ℂ F]
  [TopologicalSpace (Place ℂ F)]
  [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
  {w P Q : Place ℂ F}
-- given
  (h_w : Q ∈ (extChartAt 𝓘(ℂ, ℂ) w).source) (h_P : Q ∈ (extChartAt 𝓘(ℂ, ℂ) P).source) :
-- imply
  AnalyticAt ℂ (extChartAt 𝓘(ℂ, ℂ) P ∘ (extChartAt 𝓘(ℂ, ℂ) w).symm)
    (extChartAt 𝓘(ℂ, ℂ) w Q) := by
-- proof
  have hy : extChartAt 𝓘(ℂ, ℂ) w Q ∈
    ((extChartAt 𝓘(ℂ, ℂ) w).symm ≫ extChartAt 𝓘(ℂ, ℂ) P).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine ⟨(extChartAt 𝓘(ℂ, ℂ) w).map_source h_w, ?_⟩
    simpa only [mem_preimage, (extChartAt 𝓘(ℂ, ℂ) w).left_inv h_w] using h_P
  have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, ℂ)) (n := ω) P w hy
  rw [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at h
  apply h.analyticAt

private lemma eventually_symm_mem
  [Field F]
  [Algebra ℂ F]
  [TopologicalSpace (Place ℂ F)]
  [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
  {s : Set (Place ℂ F)}
  {P : Place ℂ F}
-- given
  (h_s : IsOpen s)
  (h_P : P ∈ s) :
-- imply
  ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ, ℂ) P P), (extChartAt 𝓘(ℂ, ℂ) P).symm z ∈ s := by
-- proof
  have hcont := continuousAt_extChartAt_symm (I := 𝓘(ℂ, ℂ)) P
  have hmem : s ∈ 𝓝 ((extChartAt 𝓘(ℂ, ℂ) P).symm (extChartAt 𝓘(ℂ, ℂ) P P)) := by
    rw [PartialEquiv.left_inv _ (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) P)]
    exact h_s.mem_nhds h_P
  refine hcont.eventually_mem hmem

private lemma analyticCoord_fields_of_center
  [Field F]
  [Algebra ℂ F]
  [TopologicalSpace (Place ℂ F)]
  [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
  {v P : Place ℂ F}
  {ζ : OpenPartialHomeomorph (Place ℂ F) ℂ}
-- given
  (h_sub : ζ.source ⊆ (extChartAt 𝓘(ℂ, ℂ) v).source)
  (h_an : AnalyticOnNhd ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm)
    (extChartAt 𝓘(ℂ, ℂ) v '' ζ.source))
  (h_der : ∀ z ∈ extChartAt 𝓘(ℂ, ℂ) v '' ζ.source,
    deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) z ≠ 0)
  (h_P : P ∈ ζ.source) :
-- imply
  AnalyticAt ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm) (extChartAt 𝓘(ℂ, ℂ) P P) ∧
  deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm) (extChartAt 𝓘(ℂ, ℂ) P P) ≠ 0 := by
-- proof
  set g₁ : ℂ → ℂ := extChartAt 𝓘(ℂ, ℂ) v ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm with hg₁
  set g₂ : ℂ → ℂ := extChartAt 𝓘(ℂ, ℂ) P ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm with hg₂
  set z₀ : ℂ := extChartAt 𝓘(ℂ, ℂ) P P with hz₀
  have h_Pv : P ∈ (extChartAt 𝓘(ℂ, ℂ) v).source := h_sub h_P
  have hg₁z₀ : g₁ z₀ = extChartAt 𝓘(ℂ, ℂ) v P := by
    rw [hg₁, hz₀, Function.comp_apply,
      PartialEquiv.left_inv _ (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) P)]
  have hevmem := eventually_symm_mem (P := P)
    (IsOpen.inter ζ.open_source (isOpen_extChartAt_source (I := 𝓘(ℂ, ℂ)) v)) ⟨h_P, h_Pv⟩
  have hev : (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm) =ᶠ[𝓝 z₀] ((ζ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) ∘ g₁) := by
    filter_upwards [hevmem] with z hz
    have h1 : (extChartAt 𝓘(ℂ, ℂ) v).symm (g₁ z) = (extChartAt 𝓘(ℂ, ℂ) P).symm z := by
      rw [hg₁, Function.comp_apply, PartialEquiv.left_inv _ hz.2]
    simp only [Function.comp_apply, h1]
  have hg₁an : AnalyticAt ℂ g₁ z₀ :=
    analyticAt_coordChange (w := P) (P := v) (Q := P)
      (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) P) h_Pv
  have houtan : AnalyticAt ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) (g₁ z₀) := by
    rw [hg₁z₀]
    exact h_an _ ⟨P, h_P, rfl⟩
  have hg₂an : AnalyticAt ℂ g₂ (g₁ z₀) := by
    rw [hg₁z₀]
    exact analyticAt_coordChange (w := v) (P := P) (Q := P) h_Pv
      (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) P)
  have hinv : (g₂ ∘ g₁) =ᶠ[𝓝 z₀] id := by
    filter_upwards [hevmem,
      (isOpen_extChartAt_target (I := 𝓘(ℂ, ℂ)) P).eventually_mem
        ((extChartAt 𝓘(ℂ, ℂ) P).map_source (mem_extChartAt_source (I := 𝓘(ℂ, ℂ)) P))]
      with z hz hzt
    have h1 : (extChartAt 𝓘(ℂ, ℂ) v).symm (g₁ z) = (extChartAt 𝓘(ℂ, ℂ) P).symm z := by
      rw [hg₁, Function.comp_apply, PartialEquiv.left_inv _ hz.2]
    simp only [Function.comp_apply, hg₂, h1, id_eq]
    exact (extChartAt 𝓘(ℂ, ℂ) P).right_inv hzt
  have hderiv1 : deriv (g₂ ∘ g₁) z₀ = 1 := by
    rw [Filter.EventuallyEq.deriv_eq hinv, deriv_id]
  have hcomp1 : deriv (g₂ ∘ g₁) z₀ = deriv g₂ (g₁ z₀) * deriv g₁ z₀ :=
    deriv_comp z₀ hg₂an.differentiableAt hg₁an.differentiableAt
  have hg₁ne : deriv g₁ z₀ ≠ 0 := by
    intro h0
    rw [hcomp1, h0, mul_zero] at hderiv1
    exact one_ne_zero hderiv1.symm
  refine ⟨(houtan.comp hg₁an).congr hev.symm, ?_⟩
  have hd : deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm) z₀ = deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) (g₁ z₀) * deriv g₁ z₀ := by
    rw [Filter.EventuallyEq.deriv_eq hev,
      deriv_comp z₀ houtan.differentiableAt hg₁an.differentiableAt]
  rw [hd]
  exact mul_ne_zero (by rw [hg₁z₀]; exact h_der _ ⟨P, h_P, rfl⟩) hg₁ne
@[path]
private lemma main
  [Field F] [Algebra ℂ F] [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)] [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)]
  {v P : Place ℂ F}
  {ζ : OpenPartialHomeomorph (Place ℂ F) ℂ}
-- given
  (h_sub : ζ.source ⊆ (extChartAt 𝓘(ℂ, ℂ) v).source)
  (h_an : AnalyticOnNhd ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) (extChartAt 𝓘(ℂ, ℂ) v '' ζ.source))
  (h_der : ∀ z ∈ extChartAt 𝓘(ℂ, ℂ) v '' ζ.source, deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) v).symm) z ≠ 0)
  (h_P : P ∈ ζ.source) :
-- imply
  AnalyticAt ℂ (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm) (extChartAt 𝓘(ℂ, ℂ) P P) ∧
    deriv (ζ ∘ (extChartAt 𝓘(ℂ, ℂ) P).symm) (extChartAt 𝓘(ℂ, ℂ) P P) ≠ 0 :=
-- proof
  analyticCoord_fields_of_center (ζ := ζ) (v := v) (P := P) h_sub h_an h_der h_P


-- created on 2026-10-23
-- updated on 2026-12-16
