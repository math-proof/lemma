import Mathlib
import Initialize.Tactic.Attr.Basic
open MeasureTheory
open Complex (I)


noncomputable def osc (l : ℝ) (u : ℝ) : ℂ := Complex.exp (I * (l : ℂ) * (u : ℂ))

private lemma norm_osc
  -- given
  (l u : ℝ) :
  -- imply
  ‖osc l u‖ = 1 := by
  -- proof
  unfold osc
  rw [Complex.norm_exp]
  simp

private lemma continuous_osc
  -- given
  (l : ℝ) :
  -- imply
  Continuous (osc l) := by
  -- proof
  unfold osc; fun_prop

private lemma hasDerivAt_osc
  -- given
  (l u : ℝ) :
  -- imply
  HasDerivAt (osc l) (I * (l : ℂ) * osc l u) u := by
  -- proof
  have h1 : HasDerivAt (fun y : ℝ => ((id y : ℝ) : ℂ)) ((1 : ℝ) : ℂ) u := (hasDerivAt_id u).ofReal_comp
  have h2 := (h1.const_mul (I * (l : ℂ))).cexp
  refine (h2.congr_deriv ?_)
  simp only [id, Complex.ofReal_one, mul_one, osc]
  ring

private lemma tendsto_atTop_zero_of_hasCompactSupport {f : ℝ → ℂ}
  -- given
  (h_f : HasCompactSupport f) :
  -- imply
  Filter.Tendsto f Filter.atTop (nhds 0) := by
  -- proof
  obtain ⟨R, hR⟩ := h_f.isCompact.bddAbove
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop R] with x hx
  exact (image_eq_zero_of_notMem_tsupport (fun h => (not_le.mpr hx) (hR h))).symm

private lemma tendsto_atBot_zero_of_hasCompactSupport {f : ℝ → ℂ}
  -- given
  (h_f : HasCompactSupport f) :
  -- imply
  Filter.Tendsto f Filter.atBot (nhds 0) := by
  -- proof
  obtain ⟨R, hR⟩ := h_f.isCompact.bddBelow
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_lt_atBot R] with x hx
  exact (image_eq_zero_of_notMem_tsupport (fun h => (not_le.mpr hx) (hR h))).symm

private lemma ibp_step {G : ℝ → ℂ}
  -- given
  (l : ℝ) (h_G : ContDiff ℝ 1 G) (h_Gc : HasCompactSupport G) :
  -- imply
  I * (l : ℂ) * ∫ u : ℝ, G u * osc l u = - ∫ u : ℝ, deriv G u * osc l u := by
  -- proof
  have hGd : Differentiable ℝ G := h_G.differentiable one_ne_zero
  have h_G'c : Continuous (deriv G) := h_G.continuous_deriv le_rfl
  have hGcont : Continuous G := h_G.continuous
  have hu : ∀ x ∈ tsupport (osc l), HasDerivAt G (deriv G x) x := fun x _ => (hGd x).hasDerivAt
  have hv : ∀ x ∈ tsupport G, HasDerivAt (osc l) (I * (l : ℂ) * osc l x) x :=
    fun x _ => hasDerivAt_osc l x
  have i1 : Integrable (G * fun x => I * (l : ℂ) * osc l x) :=
    (hGcont.mul (continuous_const.mul (continuous_osc l))).integrable_of_hasCompactSupport h_Gc.mul_right
  have i2 : Integrable (deriv G * osc l) :=
    (h_G'c.mul (continuous_osc l)).integrable_of_hasCompactSupport h_Gc.deriv.mul_right
  have hGo : HasCompactSupport (G * osc l) := h_Gc.mul_right
  have key := integral_mul_deriv_eq_deriv_mul hu hv i1 i2
    (tendsto_atBot_zero_of_hasCompactSupport hGo) (tendsto_atTop_zero_of_hasCompactSupport hGo)
  calc
    _ = ∫ u : ℝ, I * (l : ℂ) * (G u * osc l u) := (integral_const_mul _ _).symm
    _ = ∫ u : ℝ, G u * (I * (l : ℂ) * osc l u) :=
        integral_congr_ae (ae_of_all _ fun x => by ring)
    _ = 0 - 0 - ∫ u : ℝ, deriv G u * osc l u := key
    _ = - ∫ u : ℝ, deriv G u * osc l u := by ring

private lemma ibp_iter
  -- given
  (l : ℝ) :
  -- imply
  ∀ (n : ℕ) (G : ℝ → ℂ), ContDiff ℝ n G → HasCompactSupport G →
    (I * (l : ℂ)) ^ n * ∫ u : ℝ, G u * osc l u = (-1) ^ n * ∫ u : ℝ, iteratedDeriv n G u * osc l u := by
  -- proof
  intro n
  induction n with
  | zero => intro G _ _; simp [iteratedDeriv_zero]
  | succ n ih =>
    intro G h_G h_Gc
    have h_G' : ContDiff ℝ ((n : WithTop ENat) + 1) G := by simpa using h_G
    have h1 : ContDiff ℝ 1 G := h_G'.of_le (by simp)
    have hdG : ContDiff ℝ n (deriv G) := (contDiff_succ_iff_deriv.mp h_G').2.2
    have step := ibp_step l h1 h_Gc
    have rec_ := ih (deriv G) hdG h_Gc.deriv
    rw [iteratedDeriv_succ', pow_succ, pow_succ]
    calc
      _ = (I * (l : ℂ)) ^ n * ((I * (l : ℂ)) * ∫ u : ℝ, G u * osc l u) := by ring
      _ = (I * (l : ℂ)) ^ n * - ∫ u : ℝ, deriv G u * osc l u := by rw [step]
      _ = - ((I * (l : ℂ)) ^ n * ∫ u : ℝ, deriv G u * osc l u) := by ring
      _ = - ((-1) ^ n * ∫ u : ℝ, iteratedDeriv n (deriv G) u * osc l u) := by rw [rec_]
      _ = (-1) ^ n * (-1) * ∫ u : ℝ, iteratedDeriv n (deriv G) u * osc l u := by ring

private lemma norm_integral_mul_osc_le
  -- given
  (l : ℝ) (G : ℝ → ℂ) :
  -- imply
  ‖∫ u : ℝ, G u * osc l u‖ ≤ ∫ u : ℝ, ‖G u‖ := by
  -- proof
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show ‖G u * osc l u‖ = ‖G u‖
  rw [norm_mul, norm_osc, mul_one]

private lemma helper_main {N : ℕ} {H : ℝ → ℂ}
  -- given
  (l : ℝ) (h_H : ContDiff ℝ N H) (h_Hc : HasCompactSupport H) :
  -- imply
  ‖∫ u : ℝ, H u * Complex.exp (I * (l : ℂ) * (u : ℂ))‖
    ≤ 2 ^ N * ((∫ u : ℝ, ‖H u‖) + ∫ u : ℝ, ‖iteratedDeriv N H u‖) * (1 + |l|) ^ (-(N : ℝ)) := by
  -- proof
  change ‖∫ u : ℝ, H u * osc l u‖ ≤ _
  set A : ℝ := ∫ u : ℝ, ‖H u‖ with hA
  set B : ℝ := ∫ u : ℝ, ‖iteratedDeriv N H u‖ with hB
  have hA0 : 0 ≤ A := integral_nonneg fun u => norm_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun u => norm_nonneg _
  have hl0 : 0 < 1 + |l| := by positivity
  have hpow : (1 + |l|) ^ (-(N : ℝ)) = ((1 + |l|) ^ N)⁻¹ := by
    rw [Real.rpow_neg hl0.le, Real.rpow_natCast]
  rw [hpow]
  if hl : |l| ≤ 1 then
    have h1 : ‖∫ u : ℝ, H u * osc l u‖ ≤ A := norm_integral_mul_osc_le l H
    have h2 : (1 + |l|) ^ N ≤ 2 ^ N := pow_le_pow_left₀ hl0.le (by linarith) N
    have h3 : 1 ≤ 2 ^ N * ((1 + |l|) ^ N)⁻¹ := by
      rwa [← div_eq_mul_inv, one_le_div (pow_pos hl0 N)]
    calc
      _ ≤ A := h1
      _ ≤ (A + B) * 1 := by linarith
      _ ≤ (A + B) * (2 ^ N * ((1 + |l|) ^ N)⁻¹) :=
          mul_le_mul_of_nonneg_left h3 (add_nonneg hA0 hB0)
      _ = 2 ^ N * (A + B) * ((1 + |l|) ^ N)⁻¹ := by ring
  else
    have hl1 : 1 < |l| := lt_of_not_ge hl
    have hlpos : 0 < |l| := lt_trans one_pos hl1
    have hne : (I * (l : ℂ)) ^ N ≠ 0 := by
      apply pow_ne_zero
      apply mul_ne_zero Complex.I_ne_zero
      exact_mod_cast (abs_pos.mp hlpos).symm.symm
    have hid := ibp_iter l N H h_H h_Hc
    have hnI : ‖(I * (l : ℂ)) ^ N‖ = |l| ^ N := by
      rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |l| ^ N * ‖∫ u : ℝ, H u * osc l u‖ ≤ B := by
      have := congrArg (fun z => ‖z‖) hid
      simp only [norm_mul, hnI, norm_pow, norm_neg, norm_one, one_pow, one_mul] at this
      rw [this]
      exact norm_integral_mul_osc_le l _
    have hlN : 0 < |l| ^ N := pow_pos hlpos N
    have h2 : ‖∫ u : ℝ, H u * osc l u‖ ≤ B * (|l| ^ N)⁻¹ := by
      rwa [← div_eq_mul_inv, le_div_iff₀ hlN, mul_comm]
    have h3 : (|l| ^ N)⁻¹ ≤ 2 ^ N * ((1 + |l|) ^ N)⁻¹ := by
      have key : (1 + |l|) ^ N ≤ 2 ^ N * |l| ^ N := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hl0.le (by linarith) N
      have h2N : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
      calc
        _ = 2 ^ N * (2 ^ N * |l| ^ N)⁻¹ := by
          rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ h2N, one_mul]
        _ ≤ 2 ^ N * ((1 + |l|) ^ N)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hl0 N) key) (pow_nonneg zero_le_two N)
    calc
      _ ≤ B * (|l| ^ N)⁻¹ := h2
      _ ≤ (A + B) * (|l| ^ N)⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hlN.le)
      _ ≤ (A + B) * (2 ^ N * ((1 + |l|) ^ N)⁻¹) := mul_le_mul_of_nonneg_left h3 (add_nonneg hA0 hB0)
      _ = 2 ^ N * (A + B) * ((1 + |l|) ^ N)⁻¹ := by ring
/--
[MeasureTheory_norm_integral_mul_cexp_le_two_pow_mul_rpow_neg_of_contDiff_of_hasCompactSupport](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_MeasureTheory_norm_integral_mul_cexp_le_two_pow_mul_rpow_neg_of_contDiff_of_hasCompactSupport.lean)
-/
@[path]
private lemma main
  {N : ℕ}
  {H : ℝ → ℂ}
  {l : ℝ}
-- given
  (h_H : ContDiff ℝ N H)
  (h_Hc : HasCompactSupport H) :
-- imply
  ‖∫ u : ℝ, H u * Complex.exp (I * (l : ℂ) * (u : ℂ))‖
    ≤ 2 ^ N * ((∫ u : ℝ, ‖H u‖) + ∫ u : ℝ, ‖iteratedDeriv N H u‖) * (1 + |l|) ^ (-(N : ℝ)) :=
-- proof
  helper_main l h_H h_Hc


-- created on 2026-10-23
-- updated on 2026-12-17
