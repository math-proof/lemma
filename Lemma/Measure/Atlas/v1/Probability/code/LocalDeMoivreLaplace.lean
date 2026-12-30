module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Probability.LocalDeMoivreLaplace
open Asymptotics Filter Real Topology Nat ProbabilityTheory
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[localDMLIndex_tendsto_atTop](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
@[path]
private lemma main
  {x : ℝ} :
-- imply
  Tendsto (localDMLIndex x) atTop atTop := by
-- proof
  apply tendsto_atTop.mpr; intro b; rw [eventually_atTop]
  refine ⟨Nat.ceil (4 * (b : ℝ) + x ^ 2 + 4) + 1, fun n hn => ?_⟩
  simp only [localDMLIndex]
  have h_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn_cast : (n : ℝ) ≥ 4 * (b : ℝ) + x ^ 2 + 4 := by
    have h1 : (n : ℝ) ≥ (Nat.ceil (4 * (b : ℝ) + x ^ 2 + 4) : ℝ) + 1 := by exact_mod_cast hn
    linarith [Nat.le_ceil (4 * (b : ℝ) + x ^ 2 + 4)]
  exact Nat.le_floor (by nlinarith [sq_nonneg (√n + x), Real.sq_sqrt h_nn])


/--
[localDMLIndex_tendsto_atTop](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
public abbrev ProbabilityTheory.localDMLIndex_tendsto_atTop := @_root_.main



/--
[n_sub_localDMLIndex_tendsto_atTop](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
@[path]
private lemma n_sub_localDMLIndex_tendsto_atTop_path
  {x : ℝ} :
-- imply
  Tendsto (fun n => n - localDMLIndex x n) atTop atTop := by
-- proof
  apply tendsto_atTop.mpr; intro b; rw [eventually_atTop]
  refine ⟨4 * b + Nat.ceil (x ^ 2) + 4, fun n hn => ?_⟩
  simp only [localDMLIndex]
  by_cases hpos : (n : ℝ) / 2 + x * √n / 2 ≥ 0
  · have h_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn_large : (n : ℝ) ≥ 4 * (b : ℝ) + x ^ 2 + 4 := by
      have h1 : (n : ℝ) ≥ (4 * b + Nat.ceil (x ^ 2) + 4 : ℕ) := by exact_mod_cast hn
      push_cast at h1; linarith [Nat.le_ceil (x ^ 2)]
    have hx_bound : x * √n ≤ ((n : ℝ) + x ^ 2) / 2 := by
      nlinarith [sq_nonneg (√n - x), Real.sq_sqrt h_nn]
    have hfloor_upper : (⌊(n : ℝ) / 2 + x * √n / 2⌋₊ : ℝ) ≤
      (n : ℝ) / 2 + x * √n / 2 := Nat.floor_le hpos
    have h_floor_small : ⌊(n : ℝ) / 2 + x * √n / 2⌋₊ + b + 1 ≤ n := by
      have : (⌊(n : ℝ) / 2 + x * √n / 2⌋₊ : ℝ) + (b : ℝ) + 1 ≤ (n : ℝ) := by
        nlinarith [sq_nonneg x]
      exact_mod_cast this
    omega
  · simp only [Nat.floor_of_nonpos (by linarith : (n : ℝ) / 2 + x * √n / 2 ≤ 0)]
    omega


/--
[n_sub_localDMLIndex_tendsto_atTop](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
public abbrev ProbabilityTheory.n_sub_localDMLIndex_tendsto_atTop := @_root_.n_sub_localDMLIndex_tendsto_atTop_path



/--
[localDMLIndex_ratio_half](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
@[path]
private lemma localDMLIndex_ratio_half_path
  {x : ℝ} :
-- imply
  Tendsto (fun n => (localDMLIndex x n : ℝ) / (n : ℝ)) atTop (nhds (1/2)) := by
-- proof
  set y := fun n : ℕ => (n : ℝ) / 2 + x * √(n : ℝ) / 2
  have hsqrt_tendsto : Tendsto (fun n : ℕ => x / (2 * √(n : ℝ))) atTop (nhds 0) :=
    ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by norm_num : (0:ℝ) < 2)).const_div_atTop x
  have h_upper_tendsto : Tendsto (fun n : ℕ => y n / (n : ℝ)) atTop (nhds (1/2)) := by
    have heq : ∀ᶠ n : ℕ in atTop, y n / (n : ℝ) = 1/2 + x / (2 * √(n : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by linarith)
      simp only [y]; field_simp
      have h1 : √(↑n) * ((↑n : ℝ) + x * √(↑n)) =
        √(↑n) * (↑n : ℝ) + x * (√(↑n) * √(↑n)) := by ring
      rw [hsq] at h1; linarith
    refine (tendsto_congr' heq).mpr ?_
    have h := (tendsto_const_nhds (x := (1:ℝ)/2)).add hsqrt_tendsto
    simp only [add_zero] at h; exact h
  have h_lower_tendsto : Tendsto (fun n : ℕ => (y n - 1) / (n : ℝ)) atTop (nhds (1/2)) := by
    have heq : ∀ᶠ n : ℕ in atTop, (y n - 1) / (n : ℝ) = y n / (n : ℝ) - 1 / (n : ℝ) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    refine (tendsto_congr' heq).mpr ?_
    have h := h_upper_tendsto.sub tendsto_one_div_atTop_nhds_zero_nat
    simp only [sub_zero] at h; exact h
  have h_y_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) ≤ y n := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (x ^ 2 + 1))] with n hn
    simp only [y]
    have hn_cast : (n : ℝ) ≥ x ^ 2 + 1 := by
      calc (n : ℝ) ≥ (Nat.ceil (x ^ 2 + 1) : ℝ) := by exact_mod_cast hn
        _ ≥ x ^ 2 + 1 := Nat.le_ceil _
    have hnn : (0 : ℝ) ≤ (n : ℝ) := by linarith [sq_nonneg x]
    nlinarith [Real.sq_sqrt hnn, sq_abs x, sq_nonneg (√(n : ℝ) + x)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower_tendsto h_upper_tendsto ?_ ?_
  ·
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    simp only [localDMLIndex]
    exact (div_le_div_iff_of_pos_right hnn).mpr (by linarith [Nat.sub_one_lt_floor (y n)])
  ·
    filter_upwards [eventually_gt_atTop 0, h_y_pos] with n hn hy
    have hnn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    simp only [localDMLIndex]
    exact (div_le_div_iff_of_pos_right hnn).mpr (by exact_mod_cast Nat.floor_le hy)


/--
[localDMLIndex_ratio_half](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
public abbrev ProbabilityTheory.localDMLIndex_ratio_half := @_root_.localDMLIndex_ratio_half_path



/--
[factorial_eq_stirlingSeq_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
@[path]
private lemma factorial_eq_stirlingSeq_mul_path
  {m : ℕ}
-- given
  (hm : 0 < m) :
-- imply
  (m ! : ℝ) = Stirling.stirlingSeq m * √(2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
-- proof
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : (0 : ℝ) < √(2 * (m : ℝ)) :=
    Real.sqrt_pos.mpr (by linarith)
  have hpow_pos : (0 : ℝ) < ((m : ℝ) / Real.exp 1) ^ m :=
    pow_pos (div_pos hm_pos (Real.exp_pos 1)) m
  rw [Stirling.stirlingSeq]
  field_simp


/--
[factorial_eq_stirlingSeq_mul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
public abbrev ProbabilityTheory.factorial_eq_stirlingSeq_mul := @_root_.factorial_eq_stirlingSeq_mul_path



/--
[binomProb_div_gaussianApprox_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
@[path]
private lemma binomProb_div_gaussianApprox_eq_path
  {n k : ℕ}
-- given
  (hn : 0 < n)
  (hk : 0 < k)
  (hkn : k < n) :
-- imply
  binomProbHalf n k / gaussianApproxHalf n k = (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) * √(Real.pi * (n : ℝ) ^ 2 / (4 * (k : ℝ) * ((n - k : ℕ) : ℝ))) * ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) * 2 ^ n)) * Real.exp (((k : ℝ) - (n : ℝ) / 2) ^ 2 / ((n : ℝ) / 2)) := by
-- proof
  have hkn' : k ≤ n := Nat.le_of_lt hkn
  have hnk_pos : 0 < n - k := Nat.sub_pos_of_lt hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hnk_pos' : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr hnk_pos
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hexp1_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hstir_n_pos : (0 : ℝ) < Stirling.stirlingSeq n := by
    have h := Stirling.stirlingSeq'_pos (n - 1)
    rwa [show n - 1 + 1 = n from Nat.sub_one_add_one_eq_of_pos hn] at h
  have hstir_k_pos : (0 : ℝ) < Stirling.stirlingSeq k := by
    have h := Stirling.stirlingSeq'_pos (k - 1)
    rwa [show k - 1 + 1 = k from Nat.sub_one_add_one_eq_of_pos hk] at h
  have hstir_nk_pos : (0 : ℝ) < Stirling.stirlingSeq (n - k) := by
    have h := Stirling.stirlingSeq'_pos (n - k - 1)
    rwa [show n - k - 1 + 1 = n - k from Nat.sub_one_add_one_eq_of_pos hnk_pos] at h
  rw [binomProbHalf, Nat.cast_choose ℝ hkn']
  rw [factorial_eq_stirlingSeq_mul_path hn, factorial_eq_stirlingSeq_mul_path hk,
    factorial_eq_stirlingSeq_mul_path hnk_pos]
  rw [gaussianApproxHalf]
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by linarith
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by linarith
  have h2nk_pos : (0 : ℝ) < 2 * ((n - k : ℕ) : ℝ) := by linarith
  have hsq2n : (0 : ℝ) < √(2 * (n : ℝ)) := Real.sqrt_pos.mpr h2n_pos
  have hsq2k : (0 : ℝ) < √(2 * (k : ℝ)) := Real.sqrt_pos.mpr h2k_pos
  have hsq2nk : (0 : ℝ) < √(2 * ((n - k : ℕ) : ℝ)) := Real.sqrt_pos.mpr h2nk_pos
  have hne_pos : (0 : ℝ) < (n : ℝ) / Real.exp 1 := _root_.div_pos hn_pos hexp1_pos
  have hke_pos : (0 : ℝ) < (k : ℝ) / Real.exp 1 := _root_.div_pos hk_pos hexp1_pos
  have hnke_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) / Real.exp 1 := _root_.div_pos hnk_pos' hexp1_pos
  have hpow_e_cancel : ((n : ℝ) / Real.exp 1) ^ n /
    (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) =
    (n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k)) := by
    rw [div_pow, div_pow, div_pow]
    have he_ne : (Real.exp 1 : ℝ) ≠ 0 := ne_of_gt hexp1_pos
    have hek_ne : (Real.exp 1 : ℝ) ^ k ≠ 0 := pow_ne_zero _ he_ne
    have henk_ne : (Real.exp 1 : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ he_ne
    have hen_ne : (Real.exp 1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ he_ne
    have hekn : (Real.exp 1 : ℝ) ^ k * (Real.exp 1 : ℝ) ^ (n - k) = (Real.exp 1 : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hkn']
    field_simp
    linarith [hekn]
  have hsqrt_simplify : √(2 * (n : ℝ)) /
    (√(2 * (k : ℝ)) * √(2 * ((n - k : ℕ) : ℝ)) *
      √(2 / (Real.pi * (n : ℝ)))) =
    √(Real.pi * (n : ℝ) ^ 2 / (4 * (k : ℝ) * ((n - k : ℕ) : ℝ))) := by
    have hLHS_pos : (0 : ℝ) < √(2 * (n : ℝ)) /
      (√(2 * (k : ℝ)) * √(2 * ((n - k : ℕ) : ℝ)) *
        √(2 / (Real.pi * (n : ℝ)))) := by
      apply _root_.div_pos hsq2n
      apply mul_pos (mul_pos hsq2k hsq2nk)
      exact Real.sqrt_pos.mpr (_root_.div_pos (by norm_num : (0:ℝ) < 2) (mul_pos hpi_pos hn_pos))
    have hRHS_pos : (0 : ℝ) < √(Real.pi * (n : ℝ) ^ 2 / (4 * (k : ℝ) * ((n - k : ℕ) : ℝ))) :=
      Real.sqrt_pos.mpr (by positivity)
    rw [← Real.sqrt_sq (le_of_lt hLHS_pos)]
    congr 1
    rw [div_pow, Real.sq_sqrt (le_of_lt h2n_pos),
      mul_pow, mul_pow, Real.sq_sqrt (le_of_lt h2k_pos),
      Real.sq_sqrt (le_of_lt h2nk_pos),
      Real.sq_sqrt (le_of_lt (_root_.div_pos (by norm_num : (0:ℝ) < 2)
        (mul_pos hpi_pos hn_pos)))]
    field_simp
    ring
  rw [show Real.exp (-(((k : ℝ) - (n : ℝ) / 2) ^ 2 / ((n : ℝ) / 2))) =
    (Real.exp (((k : ℝ) - (n : ℝ) / 2) ^ 2 / ((n : ℝ) / 2)))⁻¹ from Real.exp_neg _]
  have hSn_ne : Stirling.stirlingSeq n ≠ 0 := ne_of_gt hstir_n_pos
  have hSk_ne : Stirling.stirlingSeq k ≠ 0 := ne_of_gt hstir_k_pos
  have hSnk_ne : Stirling.stirlingSeq (n - k) ≠ 0 := ne_of_gt hstir_nk_pos
  have hsq2n_ne : √(2 * (n : ℝ)) ≠ 0 := ne_of_gt hsq2n
  have hsq2k_ne : √(2 * (k : ℝ)) ≠ 0 := ne_of_gt hsq2k
  have hsq2nk_ne : √(2 * ((n - k : ℕ) : ℝ)) ≠ 0 := ne_of_gt hsq2nk
  have hne_pow_ne : ((n : ℝ) / Real.exp 1) ^ n ≠ 0 := ne_of_gt (pow_pos hne_pos n)
  have hke_pow_ne : ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := ne_of_gt (pow_pos hke_pos k)
  have hnke_pow_ne : (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k) ≠ 0 :=
    ne_of_gt (pow_pos hnke_pos (n - k))
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := ne_of_gt (pow_pos (by norm_num : (0:ℝ) < 2) n)
  have hsqrt_gauss_ne : √(2 / (Real.pi * (n : ℝ))) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (_root_.div_pos (by norm_num : (0:ℝ) < 2) (mul_pos hpi_pos hn_pos)))
  have hexp_ne : Real.exp (((k : ℝ) - (n : ℝ) / 2) ^ 2 / ((n : ℝ) / 2)) ≠ 0 :=
    ne_of_gt (Real.exp_pos _)
  have hsqrt_rhs_ne : √(Real.pi * (n : ℝ) ^ 2 / (4 * (k : ℝ) * ((n - k : ℕ) : ℝ))) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hn_pow_ne : (n : ℝ) ^ n ≠ 0 := ne_of_gt (pow_pos hn_pos n)
  have hk_pow_ne : (k : ℝ) ^ k ≠ 0 := ne_of_gt (pow_pos hk_pos k)
  have hnk_pow_ne : ((n - k : ℕ) : ℝ) ^ (n - k) ≠ 0 := ne_of_gt (pow_pos hnk_pos' (n - k))
  rw [← hsqrt_simplify]
  have hinv_pow : (Real.exp 1)⁻¹ ^ n = (Real.exp 1)⁻¹ ^ k * (Real.exp 1)⁻¹ ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkn']
  simp only [div_eq_mul_inv, mul_pow] at *
  rw [hinv_pow] at hne_pow_ne ⊢
  field_simp


/--
[binomProb_div_gaussianApprox_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
public abbrev ProbabilityTheory.binomProb_div_gaussianApprox_eq := @_root_.binomProb_div_gaussianApprox_eq_path



/--
[entropy_residual_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
@[path]
private lemma entropy_residual_bound_path
  {u : ℝ}
-- given
  (hu : |u| < 1 / 2) :
-- imply
  |(1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2| ≤ 6 * |u| ^ 3 := by
-- proof
  have hu1 : |u| < 1 := by linarith
  have hminu : |-u| < 1 := by rwa [abs_neg]
  have hRp : |Real.log (1 + u) - u + u ^ 2 / 2| ≤ |u| ^ 3 / (1 - |u|) := by
    have h := Real.abs_log_sub_add_sum_range_le hminu 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    simp only [abs_neg] at h
    convert h using 1
    congr 1; ring
  have hRm : |Real.log (1 - u) + u + u ^ 2 / 2| ≤ |u| ^ 3 / (1 - |u|) := by
    have h := Real.abs_log_sub_add_sum_range_le hu1 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    convert h using 1
    congr 1; ring
  set Rp := Real.log (1 + u) - u + u ^ 2 / 2
  set Rm := Real.log (1 - u) + u + u ^ 2 / 2
  have hkey : (1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2 =
    (1 + u) * Rp + (1 - u) * Rm := by
    simp only [Rp, Rm]; ring
  rw [hkey]
  have h1u : |1 + u| ≤ 3 / 2 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp (le_of_lt hu)]
  have h1mu : |1 - u| ≤ 3 / 2 := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp (le_of_lt hu)]
  have h_one_minus_u : (1 : ℝ) - |u| > 0 := by linarith [abs_nonneg u]
  have hR_bound : |u| ^ 3 / (1 - |u|) ≤ 2 * |u| ^ 3 := by
    have h2 : (1 : ℝ) - |u| ≥ 1 / 2 := by linarith [abs_nonneg u]
    have h3 : |u| ^ 3 ≥ 0 := by positivity
    calc |u| ^ 3 / (1 - |u|) ≤ |u| ^ 3 / (1 / 2) :=
      div_le_div_of_nonneg_left h3 (by linarith) h2
      _ = 2 * |u| ^ 3 := by ring
  calc |(1 + u) * Rp + (1 - u) * Rm|
    ≤ |(1 + u) * Rp| + |(1 - u) * Rm| := abs_add_le _ _
    _ = |1 + u| * |Rp| + |1 - u| * |Rm| := by rw [abs_mul, abs_mul]
    _ ≤ (3 / 2) * |Rp| + (3 / 2) * |Rm| := by gcongr
    _ ≤ (3 / 2) * (|u| ^ 3 / (1 - |u|)) + (3 / 2) * (|u| ^ 3 / (1 - |u|)) := by gcongr
    _ ≤ (3 / 2) * (2 * |u| ^ 3) + (3 / 2) * (2 * |u| ^ 3) := by gcongr
    _ = 6 * |u| ^ 3 := by ring


/--
[entropy_residual_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
public abbrev ProbabilityTheory.entropy_residual_bound := @_root_.entropy_residual_bound_path



/--
[localDMLIndex_deviation_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
@[path]
private lemma localDMLIndex_deviation_bound_path
  {x : ℝ} :
-- imply
  ∀ᶠ n in atTop, |(2 : ℝ) * (localDMLIndex x n : ℝ) - (n : ℝ)| ≤ |x| * √n + 2 := by
-- proof
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [localDMLIndex]
  set y := (n : ℝ) / 2 + x * √(↑n) / 2 with hy_def
  have h2y_eq : 2 * y = (n : ℝ) + x * √n := by simp only [y]; ring
  by_cases hy : (0 : ℝ) ≤ y
  · have hfl : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy
    have hfl2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
    rw [abs_le]
    constructor
    · nlinarith [neg_abs_le x, Real.sqrt_nonneg (n : ℝ)]
    · nlinarith [le_abs_self x, Real.sqrt_nonneg (n : ℝ)]
  · have hy' : y < 0 := by push_neg at hy; exact hy
    have hfl : ⌊y⌋₊ = 0 := Nat.floor_of_nonpos (by linarith)
    rw [hfl]; simp only [Nat.cast_zero, mul_zero, zero_sub, abs_neg]
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    have hnn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h1 : (n : ℝ) + x * √n < 0 := by nlinarith
    nlinarith [neg_le_abs x, Real.sqrt_nonneg (n : ℝ)]


/--
[localDMLIndex_deviation_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
public abbrev ProbabilityTheory.localDMLIndex_deviation_bound := @_root_.localDMLIndex_deviation_bound_path


/--
[log_power_factor_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
@[path]
private lemma log_power_factor_formula_path
  {n k : ℕ}
-- given
  (hk : 0 < k)
  (hkn : k < n) :
-- imply
  let u := ((2 : ℝ) * k - n) / n
  Real.log ((↑n : ℝ) ^ n / ((↑k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) * 2 ^ n)) + ((↑k : ℝ) - (↑n : ℝ) / 2) ^ 2 / ((↑n : ℝ) / 2) = -((↑n : ℝ) / 2) * ((1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2) := by
-- proof
  intro u
  have hn : (0 : ℝ) < (↑n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hn_ne : (↑n : ℝ) ≠ 0 := ne_of_gt hn
  have hk' : (0 : ℝ) < (↑k : ℝ) := by exact_mod_cast hk
  have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - k by omega)
  have hkn_le : k ≤ n := Nat.le_of_lt hkn
  have hkn_cast : (↑k : ℝ) + ((n - k : ℕ) : ℝ) = (↑n : ℝ) := by
    rw [Nat.cast_sub hkn_le]; linarith
  have h1pu : 1 + u = 2 * (↑k : ℝ) / (↑n : ℝ) := by simp only [u]; field_simp; ring
  have h1mu : 1 - u = 2 * ((n - k : ℕ) : ℝ) / (↑n : ℝ) := by
    simp only [u]; field_simp; linarith [hkn_cast]
  have hlog1pu : Real.log (1 + u) = Real.log 2 + Real.log (↑k : ℝ) - Real.log (↑n : ℝ) := by
    rw [h1pu, Real.log_div (by positivity : (2 : ℝ) * (↑k : ℝ) ≠ 0) hn_ne,
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (↑k : ℝ) ≠ 0)]
  have hlog1mu : Real.log (1 - u) = Real.log 2 + Real.log ((n - k : ℕ) : ℝ) - Real.log (↑n : ℝ) := by
    rw [h1mu, Real.log_div (by positivity : (2 : ℝ) * ((n-k:ℕ) : ℝ) ≠ 0) hn_ne,
      Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : ((n-k:ℕ) : ℝ) ≠ 0)]
  have hlog_pf : Real.log ((↑n : ℝ) ^ n / ((↑k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) * 2 ^ n)) =
    (↑n : ℝ) * Real.log (↑n : ℝ) - (↑k : ℝ) * Real.log (↑k : ℝ) -
    ((n - k : ℕ) : ℝ) * Real.log ((n - k : ℕ) : ℝ) - (↑n : ℝ) * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]; ring
  rw [hlog_pf, hlog1pu, hlog1mu]
  rw [show (1 : ℝ) + u = 2 * (↑k : ℝ) / (↑n : ℝ) from h1pu,
    show (1 : ℝ) - u = 2 * ((n - k : ℕ) : ℝ) / (↑n : ℝ) from h1mu]
  have hnu2 : u ^ 2 = ((2 * (↑k : ℝ) - (↑n : ℝ)) / (↑n : ℝ)) ^ 2 := by simp only [u]
  rw [hnu2]; field_simp
  linear_combination (2 * (↑n : ℝ) * Real.log 2 - 2 * (↑n : ℝ) * Real.log (↑n : ℝ)) * hkn_cast


/--
[log_power_factor_formula](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
public abbrev ProbabilityTheory.log_power_factor_formula := @_root_.log_power_factor_formula_path


/--
[dml_power_factor_tendsto_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
@[path]
private lemma dml_power_factor_tendsto_one_path
  {x : ℝ} :
-- imply
  Tendsto (fun n => let k := localDMLIndex x n
    ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) * 2 ^ n)) * Real.exp (((k : ℝ) - (n : ℝ) / 2) ^ 2 / ((n : ℝ) / 2))) atTop (nhds 1) := by
-- proof
  suffices hlog : Tendsto (fun n =>
    let k := localDMLIndex x n
    Real.log ((n : ℝ) ^ n / ((k : ℝ) ^ k * ((n - k : ℕ) : ℝ) ^ (n - k) * 2 ^ n)) +
      ((k : ℝ) - (n : ℝ) / 2) ^ 2 / ((n : ℝ) / 2))
    atTop (nhds 0) by
    have hexp := Real.tendsto_exp_nhds_zero_nhds_one.comp hlog
    apply hexp.congr'
    filter_upwards [(main (x := x)).eventually (eventually_gt_atTop 0),
      (n_sub_localDMLIndex_tendsto_atTop_path (x := x)).eventually (eventually_gt_atTop 0),
      eventually_gt_atTop 0] with n hk hnk hn
    simp only [Function.comp_def]
    exact (Real.exp_add _ _).trans (by rw [Real.exp_log (by positivity)])
  refine @squeeze_zero_norm' ℕ ℝ _ _ (fun n => 3 * (|x| + 2) ^ 3 / √n) atTop ?_ ?_
  · filter_upwards [(main (x := x)).eventually (eventually_gt_atTop 0),
    (n_sub_localDMLIndex_tendsto_atTop_path (x := x)).eventually (eventually_gt_atTop 0),
    eventually_gt_atTop 0,
    localDMLIndex_deviation_bound_path (x := x),
    eventually_ge_atTop (Nat.ceil (16 * (|x| + 2) ^ 2) + 1)] with n hk hnk hn hdev hlarge
    have hkn : localDMLIndex x n < n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsqrt_pos : (0 : ℝ) < √n := Real.sqrt_pos.mpr hn_pos
    have hsq := Real.sq_sqrt hn_pos.le
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hformula := log_power_factor_formula_path (by omega : 0 < localDMLIndex x n) hkn
    simp only [] at hformula ⊢
    rw [hformula]
    set u := ((2 : ℝ) * (localDMLIndex x n : ℝ) - (n : ℝ)) / (n : ℝ)
    have hu_bound : |u| ≤ (|x| * √n + 2) / (n : ℝ) := by
      simp only [u, abs_div, abs_of_pos hn_pos]; exact div_le_div_of_nonneg_right hdev hn_pos.le
    have hsqrt_le_n : √(n : ℝ) ≤ (n : ℝ) := by nlinarith [sq_nonneg (√(n : ℝ) - 1), hsq]
    have hbound2 : (|x| * √n + 2) / (n : ℝ) ≤ (|x| + 2) / √n := by
      rw [div_le_div_iff₀ hn_pos hsqrt_pos]; nlinarith [abs_nonneg x]
    have hsqrt_large : √n ≥ 4 * (|x| + 2) := by
      have : (n : ℝ) ≥ 16 * (|x| + 2) ^ 2 + 1 := by
        have h1 : (n : ℝ) ≥ (Nat.ceil (16 * (|x| + 2) ^ 2) + 1 : ℕ) := by exact_mod_cast hlarge
        have h2 := Nat.le_ceil (16 * (|x| + 2) ^ 2); push_cast at h1; linarith
      nlinarith [sq_nonneg (√n - 4 * (|x| + 2))]
    have hu_half : |u| < 1 / 2 := by
      have h1 : (|x| + 2) / √n ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hsqrt_pos (by norm_num : (0:ℝ) < 4)]; linarith
      linarith [le_trans hu_bound hbound2]
    have hent := entropy_residual_bound_path hu_half
    simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : (n : ℝ) / 2 > 0)]
    calc (n : ℝ) / 2 * |(1 + u) * Real.log (1 + u) + (1 - u) * Real.log (1 - u) - u ^ 2|
      ≤ (n : ℝ) / 2 * (6 * |u| ^ 3) := by gcongr
      _ ≤ (n : ℝ) / 2 * (6 * ((|x| + 2) / √n) ^ 3) := by
        gcongr; exact le_trans hu_bound hbound2
      _ = 3 * (|x| + 2) ^ 3 / √n := by
        rw [div_pow]; field_simp; nlinarith [hsq]
  · exact tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)


/--
[dml_power_factor_tendsto_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
public abbrev ProbabilityTheory.dml_power_factor_tendsto_one := @_root_.dml_power_factor_tendsto_one_path



/--
[n_sub_localDMLIndex_ratio_half](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
@[path]
private lemma n_sub_localDMLIndex_ratio_half_path
  {x : ℝ} :
-- imply
  Tendsto (fun n => ((n - localDMLIndex x n : ℕ) : ℝ) / (n : ℝ)) atTop (nhds (1/2)) := by
-- proof
  have hfn : ∀ᶠ n in atTop, localDMLIndex x n ≤ n := by
    filter_upwards [(n_sub_localDMLIndex_tendsto_atTop_path (x := x)).eventually (eventually_gt_atTop 0)]
      with n hn; omega
  have heq : ∀ᶠ n in atTop, ((n - localDMLIndex x n : ℕ) : ℝ) / (n : ℝ) =
    1 - (localDMLIndex x n : ℝ) / (n : ℝ) := by
    filter_upwards [hfn, eventually_gt_atTop 0] with n hle hn
    rw [Nat.cast_sub hle]; field_simp
  apply (tendsto_congr' heq).mpr
  have h : Tendsto (fun n : ℕ => (1 : ℝ) - (localDMLIndex x n : ℝ) / (n : ℝ)) atTop (nhds (1 - 1/2)) :=
    (tendsto_const_nhds (x := (1:ℝ))).sub (localDMLIndex_ratio_half_path (x := x))
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 from by ring] using h


/--
[n_sub_localDMLIndex_ratio_half](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
public abbrev ProbabilityTheory.n_sub_localDMLIndex_ratio_half := @_root_.n_sub_localDMLIndex_ratio_half_path


/--
[binomProbHalf_isEquivalent_gaussianApproxHalf](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
@[path]
private lemma binomProbHalf_isEquivalent_gaussianApproxHalf_path
  {x : ℝ} :
-- imply
  (fun n => binomProbHalf n (localDMLIndex x n)) ~[atTop] (fun n => gaussianApproxHalf n (localDMLIndex x n)) := by
-- proof
  rw [isEquivalent_iff_tendsto_one]
  ·
    set F := fun n : ℕ =>
      (Stirling.stirlingSeq n / (Stirling.stirlingSeq (localDMLIndex x n) *
        Stirling.stirlingSeq (n - localDMLIndex x n))) *
      √(Real.pi * (n : ℝ) ^ 2 / (4 * (localDMLIndex x n : ℝ) * ((n - localDMLIndex x n : ℕ) : ℝ))) *
      ((n : ℝ) ^ n / ((localDMLIndex x n : ℝ) ^ (localDMLIndex x n) *
        ((n - localDMLIndex x n : ℕ) : ℝ) ^ (n - localDMLIndex x n) * 2 ^ n)) *
      Real.exp (((localDMLIndex x n : ℝ) - (n : ℝ) / 2) ^ 2 / ((n : ℝ) / 2))
    suffices hF : Tendsto F atTop (nhds 1) by
      apply hF.congr'
      filter_upwards [eventually_gt_atTop 0,
        (main (x := x)).eventually (eventually_gt_atTop 0),
        (n_sub_localDMLIndex_tendsto_atTop_path (x := x)).eventually (eventually_gt_atTop 0)] with n hn hk hnk
      simp only [Pi.div_apply, F]
      exact (binomProb_div_gaussianApprox_eq_path (k := localDMLIndex x n) hn (by omega) (by omega)).symm
    show Tendsto F atTop (nhds 1)
    have hstir : Tendsto (fun n : ℕ => Stirling.stirlingSeq n /
      (Stirling.stirlingSeq (localDMLIndex x n) * Stirling.stirlingSeq (n - localDMLIndex x n)))
      atTop (nhds (√(Real.pi) / (√(Real.pi) * √(Real.pi)))) := by
      apply Filter.Tendsto.div
      · exact Stirling.tendsto_stirlingSeq_sqrt_pi
      · exact Tendsto.mul
          (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (main (x := x)))
          (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (n_sub_localDMLIndex_tendsto_atTop_path (x := x)))
      · have h : √(Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
        exact mul_ne_zero h h
    have hsqrt : Tendsto (fun n : ℕ =>
      √(Real.pi * (n : ℝ) ^ 2 / (4 * (localDMLIndex x n : ℝ) * ((n - localDMLIndex x n : ℕ) : ℝ))))
      atTop (nhds (√(Real.pi))) := by
      apply Tendsto.sqrt
      have heq2 : ∀ᶠ n : ℕ in atTop, Real.pi * (n : ℝ) ^ 2 /
        (4 * (localDMLIndex x n : ℝ) * ((n - localDMLIndex x n : ℕ) : ℝ)) =
        Real.pi / (4 * ((localDMLIndex x n : ℝ) / (n : ℝ)) *
          (((n - localDMLIndex x n : ℕ) : ℝ) / (n : ℝ))) := by
        filter_upwards [eventually_gt_atTop 0,
          (main (x := x)).eventually (eventually_gt_atTop 0),
          (n_sub_localDMLIndex_tendsto_atTop_path (x := x)).eventually (eventually_gt_atTop 0)] with n hn hk hnk
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hk_pos : (0 : ℝ) < (localDMLIndex x n : ℝ) := by exact_mod_cast hk
        have hnk_pos : (0 : ℝ) < ((n - localDMLIndex x n : ℕ) : ℝ) := by exact_mod_cast hnk
        field_simp
      apply (tendsto_congr' heq2).mpr
      have hdenom : Tendsto (fun n : ℕ => 4 * ((localDMLIndex x n : ℝ) / (n : ℝ)) *
        (((n - localDMLIndex x n : ℕ) : ℝ) / (n : ℝ))) atTop (nhds 1) := by
        have h := ((tendsto_const_nhds (x := (4:ℝ))).mul (localDMLIndex_ratio_half_path (x := x))).mul
          (n_sub_localDMLIndex_ratio_half_path (x := x))
        simpa only [show (4 : ℝ) * (1 / 2) * (1 / 2) = 1 from by ring] using h
      have h : Tendsto (fun n : ℕ => Real.pi / (4 * ((localDMLIndex x n : ℝ) / (n : ℝ)) *
        (((n - localDMLIndex x n : ℕ) : ℝ) / (n : ℝ)))) atTop (nhds (Real.pi / 1)) :=
        tendsto_const_nhds.div hdenom (by norm_num)
      rwa [div_one] at h
    have hprod_stir_sqrt : Tendsto (fun n : ℕ =>
      Stirling.stirlingSeq n / (Stirling.stirlingSeq (localDMLIndex x n) *
        Stirling.stirlingSeq (n - localDMLIndex x n)) *
      √(Real.pi * (n : ℝ) ^ 2 / (4 * (localDMLIndex x n : ℝ) * ((n - localDMLIndex x n : ℕ) : ℝ))))
      atTop (nhds 1) := by
      have h := hstir.mul hsqrt
      have hlim : √(Real.pi) / (√(Real.pi) * √(Real.pi)) *
        √(Real.pi) = 1 := by
        have hp : √(Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos; field_simp
      rwa [hlim] at h
    have hfull := hprod_stir_sqrt.mul (dml_power_factor_tendsto_one_path (x := x))
    rw [mul_one] at hfull
    exact hfull.congr (fun n => by simp only [F]; ring)
  ·
    filter_upwards [Filter.Ioi_mem_atTop 0] with n hn
    simp only [gaussianApproxHalf, Set.mem_Ioi] at hn ⊢
    apply mul_ne_zero
    · exact Real.sqrt_ne_zero'.mpr (div_pos (by norm_num : (0:ℝ) < 2)
      (mul_pos Real.pi_pos (by exact_mod_cast hn)))
    · exact (Real.exp_pos _).ne'


/--
[binomProbHalf_isEquivalent_gaussianApproxHalf](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
public abbrev ProbabilityTheory.binomProbHalf_isEquivalent_gaussianApproxHalf := @_root_.binomProbHalf_isEquivalent_gaussianApproxHalf_path



/--
[local_deMoivreLaplace_half](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/LocalDeMoivreLaplace.lean)
-/
@[path]
private lemma local_deMoivreLaplace_half_path
  {x : ℝ} :
-- imply
  Tendsto (fun n => binomProbHalf n (localDMLIndex x n) / gaussianApproxHalf n (localDMLIndex x n)) atTop (nhds 1) := by
-- proof
  have hequiv := binomProbHalf_isEquivalent_gaussianApproxHalf_path (x := x)
  rw [isEquivalent_iff_tendsto_one] at hequiv
  · exact hequiv
  ·
    filter_upwards [Filter.Ioi_mem_atTop 0] with n hn
    simp only [gaussianApproxHalf, Set.mem_Ioi] at hn ⊢
    apply mul_ne_zero
    · exact Real.sqrt_ne_zero'.mpr (div_pos (by norm_num : (0:ℝ) < 2)
      (mul_pos Real.pi_pos (by exact_mod_cast hn)))
    · exact (Real.exp_pos _).ne'


-- created on 2026-10-23
-- updated on 2026-12-30