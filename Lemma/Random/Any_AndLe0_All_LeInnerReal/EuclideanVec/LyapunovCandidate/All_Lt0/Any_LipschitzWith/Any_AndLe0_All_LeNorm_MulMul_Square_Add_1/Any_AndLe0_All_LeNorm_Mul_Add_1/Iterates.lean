import Lemma.Random.Any_AndLe0_All_LeNorm.All_Lt0.Any_LipschitzWith.Any_AndLe0_All_LeNorm_MulMul_Square_Add_1.Any_AndLe0_All_LeNorm_Mul_Add_1.Iterates
import Lemma.Real.Any_And_Ge_0_All_LeInner.of.LyapunovCandidate
open MeasureTheory Random Real


@[path]
private lemma main
  [MeasurableSpace Ω]
  {d : ℕ}
  {μ : Measure Ω}
  {x e₁ e₂ : ℕ → Ω → EuclideanVec d}
  {x₀ : EuclideanVec d}
  {α : ℕ → ℝ}
  {φ : EuclideanVec d → ℝ}
  {f φ' : EuclideanVec d → EuclideanVec d}
-- given
  (h₀ : Iterates x x₀ f e₁ e₂ α)
  (h₁ : ∃ C, C ≥ 0 ∧ ∀ᵐ ω ∂μ, ∀ n, ‖e₁ (n + 1) ω‖ ≤ C * α n * (‖x n ω‖ + 1))
  (h₂ : ∃ C, C ≥ 0 ∧ ∀ᵐ ω ∂μ, ∀ n, ‖e₂ (n + 1) ω‖ ≤ C * α n ^ 2 * (‖x n ω‖ + 1))
  (h₃ : ∃ L, LipschitzWith L f)
  (h₄ : ∀ n, α n > 0)
  (h₅ : LyapunovCandidate φ φ')  (n : ℕ)
  (z y : EuclideanVec d) :
-- imply
  ∃ C, C ≥ 0 ∧ ∀ᵐ ω ∂μ, inner ℝ (φ' (x n ω - z)) y ≤ C * √(φ y) := by
-- proof
  obtain ⟨C₁, hC₁, hle⟩ := h₅.le_norm
  obtain ⟨C₂, hC₂, hx⟩ :=
    Any_AndLe0_All_LeNorm.All_Lt0.Any_LipschitzWith.Any_AndLe0_All_LeNorm_MulMul_Square_Add_1.Any_AndLe0_All_LeNorm_Mul_Add_1.Iterates h₀ h₁ h₂ h₃ h₄ n
  obtain ⟨C₃, hC₃, hinner⟩ := Any_And_Ge_0_All_LeInner.of.LyapunovCandidate h₅
  refine ⟨C₃ * (C₁ * (C₂ + ‖z‖)), by positivity, ?_⟩
  filter_upwards [hx] with ω hω
  have h : √(φ (x n ω - z)) ≤ C₁ * (C₂ + ‖z‖) :=
    (hle _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) hC₁)
  calc
    _ ≤ C₃ * √(φ (x n ω - z)) * √(φ y) := hinner _ _
    _ ≤ C₃ * (C₁ * (C₂ + ‖z‖)) * √(φ y) := by gcongr


-- created on 2026-09-26
-- updated on 2026-11-17
