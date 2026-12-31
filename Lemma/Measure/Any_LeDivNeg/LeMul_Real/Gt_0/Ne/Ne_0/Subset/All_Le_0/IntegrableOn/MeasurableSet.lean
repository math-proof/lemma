import Mathlib
import Initialize.Tactic.Attr.Basic

open MeasureTheory Metric

/--
[MeasureTheory_exists_div_le_of_le_setAverage_of_nonpos](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_MeasureTheory_exists_div_le_of_le_setAverage_of_nonpos.lean)
-/
@[path]
private lemma main
  [MeasurableSpace α]
  {μ : MeasureTheory.Measure α}
  {s E : Set α}
  {ψ : α → ℝ}
  {A θ : ℝ}
-- given
  (h₀ : MeasurableSet s)
  (h₁ : MeasureTheory.IntegrableOn ψ s μ)
  (h₂ : ∀ x ∈ s, ψ x ≤ 0)
  (h₃ : E ⊆ s)
  (h₄ : μ s ≠ 0)
  (h₅ : μ s ≠ ⊤)
  (h₆ : θ > 0)
  (h₇ : θ * μ.real s ≤ μ.real E)
  (h₈ : -A ≤ ⨍ x in s, ψ x ∂μ) :
-- imply
  ∃ x ∈ E, -A / θ ≤ ψ x := by
-- proof
  have hψ0' : ∀ᵐ x ∂μ.restrict s, ψ x ≤ 0 := ae_restrict_of_forall_mem h₀ h₂
  have hsr : 0 < μ.real s := ENNReal.toReal_pos h₄ h₅
  have hEr : 0 < μ.real E := lt_of_lt_of_le (mul_pos h₆ hsr) h₇
  have hEtop : μ E ≠ ⊤ := measure_ne_top_of_subset h₃ h₅
  have hE0 : μ E ≠ 0 := fun h ↦ hEr.ne' ((measureReal_eq_zero_iff hEtop).mpr h)
  have hψE : IntegrableOn ψ E μ := h₁.mono_set h₃
  have h1 : ∫ x in s, ψ x ∂μ ≤ ∫ x in E, ψ x ∂μ := by
    have := setIntegral_mono_set (μ := μ) (f := fun x ↦ -ψ x) h₁.neg
      (hψ0'.mono fun x hx ↦ by simpa using hx) h₃.eventuallyLE
    simpa [integral_neg] using this
  have h2 : -A * μ.real s ≤ ∫ x in s, ψ x ∂μ := by
    rw [← measure_smul_setAverage ψ h₅, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left h₈ hsr.le
  have hA0 : 0 ≤ A := by
    have : ⨍ x in s, ψ x ∂μ ≤ 0 := by
      rw [setAverage_eq, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hsr.le) (integral_nonpos_of_ae hψ0')
    linarith
  have h3 : -A / θ ≤ ⨍ x in E, ψ x ∂μ := by
    rw [setAverage_eq, smul_eq_mul]
    have h4 : -A * (μ.real E / θ) ≤ -A * μ.real s := by
      have : μ.real s ≤ μ.real E / θ := by rw [le_div_iff₀ h₆, mul_comm]; exact h₇
      exact mul_le_mul_of_nonpos_left this (by linarith)
    calc -A / θ = (μ.real E)⁻¹ * (-A * (μ.real E / θ)) := by field_simp
      _ ≤ (μ.real E)⁻¹ * ∫ x in E, ψ x ∂μ :=
        mul_le_mul_of_nonneg_left (h4.trans (h2.trans h1)) (inv_nonneg.mpr hEr.le)
  obtain ⟨x, hx, hle⟩ := exists_setAverage_le hE0 hEtop hψE
  exact ⟨x, hx, h3.trans hle⟩


-- created on 2026-10-05
-- updated on 2027-01-01
