import Lemma.Random.Integral.eq.Integral_ArgsIndentedIntegral.All_LeNorm.StronglyMeasurable
open MeasureTheory ProbabilityTheory PolicyGradient PolicyGradient.Model Random Finset


/--
Markov property along histories: `𝔼[G(ω[..n]) * g(ω[n+1])] = 𝔼[G(ω[..n]) * ∫ z, g z ∂(K θ ω[n])]`.
-/
@[path]
private lemma main
  [MeasurableSpace 𝒮] [ReferenceMeasure 𝒜]
  {M : Model Θ 𝒮 𝒜} [StochasticPolicy M.toPolicy] [Model.HasMeasurableEnv M]
  {n : ℕ}
  {G : (Π _ : Finset.Iic n, ℝ × 𝒮 × 𝒜) → ℝ}
  {g : ℝ × 𝒮 × 𝒜 → ℝ}
  {C₀ C : ℝ}
-- given
  (h₀ : StronglyMeasurable G)
  (h₁ : ∀ h, ‖G h‖ ≤ C₀)
  (h₂ : StronglyMeasurable g)
  (h₃ : ∀ z, ‖g z‖ ≤ C)
  (θ : Θ) :
-- imply
  ∫ ω, G (Preorder.frestrictLe n ω) * g (ω (n + 1)) ∂(M θ) =
    ∫ ω, G (Preorder.frestrictLe n ω) * ∫ z, g z ∂(M.K θ (ω n)) ∂(M θ) := by
-- proof
  have hbound : ∀ p : (Π _ : Finset.Iic n, ℝ × 𝒮 × 𝒜) × ℝ × 𝒮 × 𝒜,
      ‖G p.1 * g p.2‖ ≤ C₀ * C := fun p => by
    rw [norm_mul]
    exact mul_le_mul (h₁ _) (h₃ _) (norm_nonneg _) ((norm_nonneg _).trans (h₁ p.1))
  rw [Integral.eq.Integral_ArgsIndentedIntegral.All_LeNorm.StronglyMeasurable (M := M)
    ((h₀.comp_measurable measurable_fst).mul (h₂.comp_measurable measurable_snd)) (n := n)
    (φ := fun p => G p.1 * g p.2) hbound (C := C₀ * C) θ]
  simp_rw [integral_const_mul]
  have hm : StronglyMeasurable (fun h : (Π _ : Finset.Iic n, ℝ × 𝒮 × 𝒜) =>
      G h * ∫ z, g z ∂(M.K θ (h ⟨n, mem_Iic.2 le_rfl⟩))) := by
    refine h₀.mul ?_
    exact (h₂.comp_measurable measurable_snd).integral_kernel_prod_right' (κ := M.step θ n)
  rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
  rfl


-- created on 2026-10-20
-- updated on 2026-12-11