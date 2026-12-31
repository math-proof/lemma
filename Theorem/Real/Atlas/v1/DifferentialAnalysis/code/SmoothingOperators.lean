module
public import Mathlib
public import Def.v1.Atlas.DifferentialAnalysis.code.SmoothingOperators
public section


/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

open scoped SchwartzMap
open MvPolynomial SchwartzMap

noncomputable section

namespace DifferentialOperators
open SchwartzMap Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Taylor remainder estimate in Schwartz seminorms.** The
`(k, n)`-seminorm of the first-order Taylor remainder
`ψ(· - h) - ψ + Dψ · h` is `O(‖h‖²)`, with the implicit constant a fixed
linear combination of `(k, n+2)`-seminorms of `ψ`. -/
theorem seminorm_taylor_remainder_le
    (ψ : 𝓢(E, ℂ)) (k n : ℕ) (h : E) (hh : ‖h‖ ≤ 1) :
    SchwartzMap.seminorm ℂ k n (compSubConstCLM ℂ h ψ - ψ +
      SchwartzMap.evalCLM ℂ E ℂ h (SchwartzMap.fderivCLM ℂ E ℂ ψ)) ≤
      2 ^ k * (Finset.Iic (k, n + 2)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) ψ * ‖h‖ ^ 2 := by sorry

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **Schwartz Taylor remainder is `o(h)`.** Pushing the Taylor remainder
through a continuous linear map `L` gives a `o(h)` quantity as `h → 0`,
which is what's needed to establish Fréchet differentiability of
`x ↦ L (ψ(· - x))`. -/
theorem schwartz_taylor_remainder_isLittleO
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : 𝓢(E, ℂ) →L[ℂ] F) (ψ : 𝓢(E, ℂ)) (x₀ : E) :
    (fun h => L (compSubConstCLM ℂ x₀
      (compSubConstCLM ℂ h ψ - ψ +
        SchwartzMap.evalCLM ℂ E ℂ h (SchwartzMap.fderivCLM ℂ E ℂ ψ)))) =o[nhds 0] fun h => h := by

  set R : E → 𝓢(E, ℂ) := fun h => compSubConstCLM ℂ h ψ - ψ +
    SchwartzMap.evalCLM ℂ E ℂ h (SchwartzMap.fderivCLM ℂ E ℂ ψ)

  let q : Seminorm ℂ 𝓢(E, ℂ) := (normSeminorm ℂ F).comp L.toLinearMap
  have hq_cont : Continuous q := continuous_norm.comp L.continuous
  obtain ⟨s, C_L, _, hCL⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ E ℂ) q hq_cont


  let kmax : ℕ := s.sup (fun m => m.1)

  let Kx : ℝ := (1 + ‖x₀‖) ^ kmax * 2 ^ kmax

  let C_ψ : NNReal := s.sup (fun m =>
    (Finset.Iic (m.1, m.2)).sup (fun p =>
      ⟨2 ^ p.1 * (Finset.Iic (p.1, p.2 + 2)).sup
        (fun q' => SchwartzMap.seminorm ℂ q'.1 q'.2) ψ, by positivity⟩))

  let C_total : ℝ := ↑C_L * Kx * ↑C_ψ

  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨min 1 (c / (C_total + 1)), by positivity, fun {h} hh => ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ ≤ 1 := le_trans (le_of_lt hh) (min_le_left _ _)
  have hh_lt : ‖h‖ < c / (C_total + 1) := lt_of_lt_of_le hh (min_le_right _ _)

  have hL_bound : q (compSubConstCLM ℂ x₀ (R h)) ≤
      (C_L • s.sup (schwartzSeminormFamily ℂ E ℂ)) (compSubConstCLM ℂ x₀ (R h)) :=
    hCL _

  have hsup_Rh : (s.sup (schwartzSeminormFamily ℂ E ℂ)) (compSubConstCLM ℂ x₀ (R h)) ≤
      Kx * ↑C_ψ * ‖h‖ ^ 2 := by
    apply Seminorm.finset_sup_apply_le (by positivity)
    intro m hm

    have hTx := Real.Atlas.v1.DifferentialAnalysis.code.SchwartzTranslation (𝕜 := ℂ) (k := m.1) (n := m.2) (φ := R h) (x := x₀)

    have hsup_R : (Finset.Iic (m.1, m.2)).sup (fun p => SchwartzMap.seminorm ℂ p.1 p.2) (R h) ≤
        ↑C_ψ * ‖h‖ ^ 2 := by
      apply Seminorm.finset_sup_apply_le (by positivity)
      intro p hp

      have hrem := seminorm_taylor_remainder_le ψ p.1 p.2 h hh1
      have hCψ_le : 2 ^ p.1 * (Finset.Iic (p.1, p.2 + 2)).sup
          (fun q' => SchwartzMap.seminorm ℂ q'.1 q'.2) ψ ≤ ↑C_ψ := by
        have h1 : (⟨2 ^ p.1 * (Finset.Iic (p.1, p.2 + 2)).sup
            (fun q' => SchwartzMap.seminorm ℂ q'.1 q'.2) ψ, by positivity⟩ : NNReal) ≤ C_ψ := by
          apply le_trans (Finset.le_sup (f := fun p : ℕ × ℕ =>
            (⟨2 ^ p.1 * (Finset.Iic (p.1, p.2 + 2)).sup
              (fun q' => SchwartzMap.seminorm ℂ q'.1 q'.2) ψ, by positivity⟩ : NNReal)) hp)
          apply Finset.le_sup (f := fun m : ℕ × ℕ =>
            (Finset.Iic (m.1, m.2)).sup (fun p : ℕ × ℕ =>
              (⟨2 ^ p.1 * (Finset.Iic (p.1, p.2 + 2)).sup
                (fun q' => SchwartzMap.seminorm ℂ q'.1 q'.2) ψ, by positivity⟩ : NNReal))) hm
        exact_mod_cast h1
      linarith [mul_le_mul_of_nonneg_right hCψ_le (by positivity : (0 : ℝ) ≤ ‖h‖ ^ 2)]

    have hm1_le : m.1 ≤ kmax := Finset.le_sup (f := fun m => m.1) hm
    have h1x : 1 ≤ 1 + ‖x₀‖ := le_add_of_nonneg_right (norm_nonneg _)
    calc SchwartzMap.seminorm ℂ m.1 m.2 (compSubConstCLM ℂ x₀ (R h))
        ≤ (1 + ‖x₀‖) ^ m.1 * 2 ^ m.1 *
            (Finset.Iic (m.1, m.2)).sup (fun p => SchwartzMap.seminorm ℂ p.1 p.2) (R h) := hTx
      _ ≤ (1 + ‖x₀‖) ^ m.1 * 2 ^ m.1 * (↑C_ψ * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsup_R (by positivity)
      _ ≤ (1 + ‖x₀‖) ^ kmax * 2 ^ kmax * (↑C_ψ * ‖h‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul (pow_le_pow_right₀ h1x hm1_le)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm1_le)
            (by positivity) (by positivity)
      _ = Kx * ↑C_ψ * ‖h‖ ^ 2 := by ring

  have hq_eq : q (compSubConstCLM ℂ x₀ (R h)) = ‖L (compSubConstCLM ℂ x₀ (R h))‖ := rfl
  show ‖L (compSubConstCLM ℂ x₀ (R h))‖ ≤ c * ‖h‖
  have hbound_final : ‖L (compSubConstCLM ℂ x₀ (R h))‖ ≤ C_total * ‖h‖ ^ 2 :=
    calc ‖L (compSubConstCLM ℂ x₀ (R h))‖
        = q (compSubConstCLM ℂ x₀ (R h)) := hq_eq.symm
      _ ≤ (C_L • s.sup (schwartzSeminormFamily ℂ E ℂ)) (compSubConstCLM ℂ x₀ (R h)) := hL_bound
      _ = ↑C_L * (s.sup (schwartzSeminormFamily ℂ E ℂ)) (compSubConstCLM ℂ x₀ (R h)) := rfl
      _ ≤ ↑C_L * (Kx * ↑C_ψ * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hsup_Rh (by positivity)
      _ = C_total * ‖h‖ ^ 2 := by ring


  calc ‖L (compSubConstCLM ℂ x₀ (R h))‖
      ≤ C_total * ‖h‖ ^ 2 := hbound_final
    _ = C_total * ‖h‖ * ‖h‖ := by ring
    _ ≤ c * ‖h‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hCt_pos : (0 : ℝ) < C_total + 1 := by positivity
        exact le_of_lt (calc C_total * ‖h‖
            ≤ (C_total + 1) * ‖h‖ :=
              mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
          _ < (C_total + 1) * (c / (C_total + 1)) :=
              mul_lt_mul_of_pos_left hh_lt hCt_pos
          _ = c := mul_div_cancel₀ c (ne_of_gt hCt_pos))


/-- **Inductive step for smoothness of `x ↦ L(ψ(· - x))`.** Given that
the same conclusion holds at level `n` for every `ψ`, the function
`x ↦ L(ψ(· - x))` has an `n`-times continuously differentiable derivative
at every point. -/
theorem schwartz_translation_hasFDerivAt_contDiff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : 𝓢(E, ℂ) →L[ℂ] F) (ψ : 𝓢(E, ℂ)) (n : ℕ)
    (ih : ∀ ψ' : 𝓢(E, ℂ), ContDiff ℝ (↑n) (fun x => L (compSubConstCLM ℂ x ψ'))) :
    ∃ f' : E → (E →L[ℝ] F),
      ContDiff ℝ (↑n) f' ∧ ∀ x, HasFDerivAt (fun x => L (compSubConstCLM ℂ x ψ)) (f' x) x := by
  set ψ' := SchwartzMap.fderivCLM ℂ E ℂ ψ
  set f' : E → (E →L[ℝ] F) := fun x =>
    -({ toFun := fun h => L (compSubConstCLM ℂ x (SchwartzMap.evalCLM ℂ E ℂ h ψ'))
        map_add' := by
          intro h₁ h₂
          have : SchwartzMap.evalCLM ℂ E ℂ (h₁ + h₂) ψ' =
                 SchwartzMap.evalCLM ℂ E ℂ h₁ ψ' + SchwartzMap.evalCLM ℂ E ℂ h₂ ψ' := by
            ext y; simp only [SchwartzMap.evalCLM_apply_apply, map_add, SchwartzMap.add_apply]
          rw [this, map_add, map_add]
        map_smul' := by
          intro r h
          simp only [RingHom.id_apply]
          have : SchwartzMap.evalCLM ℂ E ℂ (r • h) ψ' =
                 (r : ℂ) • SchwartzMap.evalCLM ℂ E ℂ h ψ' := by
            ext y
            simp only [SchwartzMap.evalCLM_apply_apply, SchwartzMap.smul_apply, map_smul]; rfl
          rw [this, map_smul, map_smul]; rfl } : E →ₗ[ℝ] F).toContinuousLinearMap
  refine ⟨f', ?_, ?_⟩
  · rw [contDiff_clm_apply_iff]
    intro h
    show ContDiff ℝ ↑n fun x => f' x h
    have hf'eq : (fun x => f' x h) =
        fun x => -L (compSubConstCLM ℂ x (SchwartzMap.evalCLM ℂ E ℂ h ψ')) := by
      ext x; rfl
    rw [hf'eq]
    exact (ih (SchwartzMap.evalCLM ℂ E ℂ h ψ')).neg
  · intro x₀
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hrw : ∀ h : E,
        L (compSubConstCLM ℂ (x₀ + h) ψ) - L (compSubConstCLM ℂ x₀ ψ) - f' x₀ h =
        L (compSubConstCLM ℂ x₀
          (compSubConstCLM ℂ h ψ - ψ + SchwartzMap.evalCLM ℂ E ℂ h ψ')) := by
      intro h
      have hcomp : compSubConstCLM ℂ (x₀ + h) ψ =
          compSubConstCLM ℂ x₀ (compSubConstCLM ℂ h ψ) := by
        rw [SchwartzMap.compSubConstCLM_comp]; congr 1; abel
      have hf' : f' x₀ h = -L (compSubConstCLM ℂ x₀ (SchwartzMap.evalCLM ℂ E ℂ h ψ')) := rfl
      rw [hcomp, hf', sub_neg_eq_add, ← map_sub L, ← map_add L,
          ← map_sub (compSubConstCLM ℂ x₀), ← map_add (compSubConstCLM ℂ x₀)]
    simp_rw [hrw]
    exact schwartz_taylor_remainder_isLittleO L ψ x₀

/-- **Smoothness of translation in `Schwartz`.** For any continuous linear
map `L : 𝓢(E, ℂ) →L[ℂ] F`, the map `x ↦ L(φ(· - x))` is `C^∞` on `E`. -/
theorem contDiff_schwartz_translation_clm
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : 𝓢(E, ℂ) →L[ℂ] F) (φ : 𝓢(E, ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => L (compSubConstCLM ℂ x φ)) := by
  rw [contDiff_infty]
  intro n
  suffices ∀ ψ : 𝓢(E, ℂ), ContDiff ℝ (↑n) (fun x => L (compSubConstCLM ℂ x ψ)) from this φ
  induction n with
  | zero =>
    intro ψ
    simp only [CharP.cast_eq_zero, contDiff_zero]
    exact L.continuous.comp (schwartz_compSubConstCLM_continuous ψ)
  | succ n ih =>
    intro ψ
    have hcast : ((↑(n + 1) : WithTop ℕ∞)) = (↑n : WithTop ℕ∞) + 1 := by push_cast; ring
    rw [hcast, contDiff_succ_iff_hasFDerivAt]
    exact schwartz_translation_hasFDerivAt_contDiff L ψ n ih

end DifferentialOperators

namespace SmoothingOperators

open scoped LineDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


/-- Smoothing by a tempered distribution: convolving a tempered distribution
`u` with a Schwartz function `φ` (via the family of translations
`x ↦ u(φ(·−x))`) produces a smooth function. -/
theorem smoothing_produces_smooth
    (u : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : E => u (compSubConstCLM ℂ x φ)) :=
  DifferentialOperators.contDiff_schwartz_translation_clm u φ


omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The Fréchet derivative of `z ↦ L(ψ(·−z))` at `x` evaluated on `h` equals
`L(∂_{-h} ψ (·−x))`: differentiating the family of translations in the
spatial variable produces a line derivative of `ψ` (in the opposite
direction) inside `L`. -/
theorem schwartz_translation_fderiv_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : 𝓢(E, ℂ) →L[ℂ] F) (ψ : 𝓢(E, ℂ)) (x h : E) :
    fderiv ℝ (fun z => L (compSubConstCLM ℂ z ψ)) x h =
      L (compSubConstCLM ℂ x (∂_{-h} ψ)) := by

  have hlinederiv_eq : (∂_{-h} ψ : 𝓢(E, ℂ)) =
      -(SchwartzMap.evalCLM ℂ E ℂ h (SchwartzMap.fderivCLM ℂ E ℂ ψ)) := by
    ext y
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.neg_apply,
      SchwartzMap.evalCLM_apply_apply, SchwartzMap.fderivCLM_apply, map_neg]

  set ψ' := SchwartzMap.fderivCLM ℂ E ℂ ψ
  set g : E →L[ℝ] F :=
    -({ toFun := fun v => L (compSubConstCLM ℂ x (SchwartzMap.evalCLM ℂ E ℂ v ψ'))
        map_add' := by
          intro h₁ h₂
          have : SchwartzMap.evalCLM ℂ E ℂ (h₁ + h₂) ψ' =
                 SchwartzMap.evalCLM ℂ E ℂ h₁ ψ' + SchwartzMap.evalCLM ℂ E ℂ h₂ ψ' := by
            ext y; simp only [SchwartzMap.evalCLM_apply_apply, map_add, SchwartzMap.add_apply]
          rw [this, map_add, map_add]
        map_smul' := by
          intro r v
          simp only [RingHom.id_apply]
          have : SchwartzMap.evalCLM ℂ E ℂ (r • v) ψ' =
                 (r : ℂ) • SchwartzMap.evalCLM ℂ E ℂ v ψ' := by
            ext y
            simp only [SchwartzMap.evalCLM_apply_apply, SchwartzMap.smul_apply, map_smul]; rfl
          rw [this, map_smul, map_smul]; rfl } : E →ₗ[ℝ] F).toContinuousLinearMap

  suffices hfd : HasFDerivAt (fun z => L (compSubConstCLM ℂ z ψ)) g x by
    rw [hfd.fderiv]

    show g h = L (compSubConstCLM ℂ x (∂_{-h} ψ))
    simp only [g, ContinuousLinearMap.neg_apply]
    show -L (compSubConstCLM ℂ x (SchwartzMap.evalCLM ℂ E ℂ h ψ')) =
      L (compSubConstCLM ℂ x (∂_{-h} ψ))
    rw [hlinederiv_eq, map_neg, map_neg]

  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrw : ∀ v : E,
      L (compSubConstCLM ℂ (x + v) ψ) - L (compSubConstCLM ℂ x ψ) - g v =
      L (compSubConstCLM ℂ x
        (compSubConstCLM ℂ v ψ - ψ + SchwartzMap.evalCLM ℂ E ℂ v ψ')) := by
    intro v
    have hcomp : compSubConstCLM ℂ (x + v) ψ =
        compSubConstCLM ℂ x (compSubConstCLM ℂ v ψ) := by
      rw [SchwartzMap.compSubConstCLM_comp]; congr 1; abel
    have hg : g v = -L (compSubConstCLM ℂ x (SchwartzMap.evalCLM ℂ E ℂ v ψ')) := rfl
    rw [hcomp, hg, sub_neg_eq_add, ← map_sub L, ← map_add L,
        ← map_sub (compSubConstCLM ℂ x), ← map_add (compSubConstCLM ℂ x)]
  simp_rw [hrw]
  exact DifferentialOperators.schwartz_taylor_remainder_isLittleO L ψ x


/-- Line derivative of the smoothed function: the directional derivative of
`x ↦ u(φ(·−x))` along `m` equals `u` applied to `∂_{-m} φ` translated to `x`.
This is the distributional identity used to differentiate the smoothing. -/
theorem smoothing_lineDeriv
    (u : 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) (m : E) (x : E) :
    lineDeriv ℝ (fun z : E => u (compSubConstCLM ℂ z φ)) x m =
      u (compSubConstCLM ℂ x (∂_{-m} φ)) := by
  have hdiff : DifferentiableAt ℝ (fun z => u (compSubConstCLM ℂ z φ)) x :=
    (DifferentialOperators.contDiff_schwartz_translation_clm u φ).differentiable (by simp)
      |>.differentiableAt
  rw [hdiff.lineDeriv_eq_fderiv]
  exact schwartz_translation_fderiv_apply u φ x m

end SmoothingOperators
