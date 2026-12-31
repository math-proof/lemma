import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.CombinatorialOptimization.code.Ellipsoid.VolumeContraction


open Matrix Real EllipsoidMethod



/--
[quadForm_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Ellipsoid/VolumeContraction.lean)
-/
@[path]
private lemma quadForm_pos
  {n : ℕ}
  {D : Matrix (Fin n) (Fin n) ℝ}
  {a : Fin n → ℝ}
-- given
  (hD : D.PosDef)
  (ha : a ≠ 0) :
-- imply
  0 < dotProduct a (D.mulVec a) := by
-- proof
  have h := hD.dotProduct_mulVec_pos ha
  rwa [star_trivial] at h



/--
[det_sub_smul_vecMulVec_of_isUnit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Ellipsoid/VolumeContraction.lean)
-/
@[path]
private lemma det_sub_smul_vecMulVec_of_isUnit
  {n : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ}
  {t : ℝ}
  {u v : Fin n → ℝ}
-- given
  (hA : IsUnit A.det) :
-- imply
  (A - t • vecMulVec u v).det = A.det * (1 - t * dotProduct v (A⁻¹.mulVec u)) := by
-- proof
  have hmulvec : A.mulVec (A⁻¹.mulVec u) = u := by
    rw [mulVec_mulVec, mul_nonsing_inv A hA, one_mulVec]
  have hfactor : A - t • vecMulVec u v = A * (1 - t • vecMulVec (A⁻¹.mulVec u) v) := by
    rw [mul_sub, Matrix.mul_one, mul_smul_comm, mul_vecMulVec, hmulvec]
  rw [hfactor, det_mul]
  congr 1
  have h1 : t • vecMulVec (A⁻¹.mulVec u) v = vecMulVec (t • A⁻¹.mulVec u) v := by
    ext i j; simp [vecMulVec, mul_assoc]
  rw [h1, vecMulVec_eq (Fin 1)]
  have hcol : replicateCol (Fin 1) (-(t • A⁻¹.mulVec u)) =
      -replicateCol (Fin 1) (t • A⁻¹.mulVec u) := by
    ext i j; simp [replicateCol]
  rw [sub_eq_add_neg, ← Matrix.neg_mul, ← hcol, det_one_add_replicateCol_mul_replicateRow]
  congr 1
  simp only [dotProduct, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring



/--
[updateMatrix_det_ratio](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Ellipsoid/VolumeContraction.lean)
-/
@[path]
private lemma updateMatrix_det_ratio
  {n : ℕ}
  {D : Matrix (Fin n) (Fin n) ℝ}
  {a : Fin n → ℝ}
-- given
  (hn : 1 < n)
  (hD : D.PosDef)
  (ha : a ≠ 0) :
-- imply
  (updateMatrix D a).det / D.det = ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ n * (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
-- proof
  have hDetUnit : IsUnit D.det := by
    rw [isUnit_iff_ne_zero]; exact ne_of_gt hD.det_pos
  have haDa_pos := quadForm_pos (D := D) (a := a) hD ha
  have haDa_ne : dotProduct a (D.mulVec a) ≠ 0 := ne_of_gt haDa_pos
  have hdet_pos : (0 : ℝ) < D.det := hD.det_pos
  unfold updateMatrix
  rw [det_smul, Fintype.card_fin]
  have hcoeff : (2 / ((n : ℝ) + 1)) • (1 / dotProduct a (D.mulVec a)) •
    vecMulVec (D.mulVec a) (D.mulVec a) =
    (2 / ((n : ℝ) + 1) / dotProduct a (D.mulVec a)) •
      vecMulVec (D.mulVec a) (D.mulVec a) := by
    rw [smul_smul]; ring_nf
  rw [hcoeff]
  rw [det_sub_smul_vecMulVec_of_isUnit (A := D) (t := 2 / ((n : ℝ) + 1) / dotProduct a (D.mulVec a))
    (u := D.mulVec a) (v := D.mulVec a) hDetUnit]
  have hinv : D⁻¹.mulVec (D.mulVec a) = a := by
    rw [mulVec_mulVec, nonsing_inv_mul D hDetUnit, one_mulVec]
  rw [hinv, dotProduct_comm (D.mulVec a) a]
  have hsimp : 2 / ((n : ℝ) + 1) / dotProduct a (D.mulVec a) * dotProduct a (D.mulVec a)
    = 2 / ((n : ℝ) + 1) := by
    field_simp
  rw [hsimp, mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt hdet_pos)]
  congr 1
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp
  ring



/--
[volume_ratio_numerical_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Ellipsoid/VolumeContraction.lean)
-/
@[path]
private lemma volume_ratio_numerical_bound
  {n : ℕ}
-- given
  (hn : 1 < n) :
-- imply
  ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ n * (((n : ℝ) - 1) / ((n : ℝ) + 1)) ≤ Real.exp (-1 / ((n : ℝ) + 1)) := by
-- proof
  have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn1_pos' : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hnsq_sub : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  have hLHS_pos : (0 : ℝ) < ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ^ n *
    (((n : ℝ) - 1) / ((n : ℝ) + 1)) := by
    apply mul_pos
    · apply pow_pos; apply div_pos; positivity; linarith
    · apply div_pos <;> linarith
  rw [← Real.log_le_log_iff hLHS_pos (exp_pos _), Real.log_exp]
  rw [Real.log_mul (ne_of_gt (pow_pos (div_pos (by positivity : (0:ℝ) < (n:ℝ)^2) hnsq_sub) n))
    (ne_of_gt (div_pos hn1_pos' hn1_pos)),
    Real.log_pow]
  have hstep1 : (n : ℝ) * Real.log ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ≤
    (n : ℝ) / ((n : ℝ) ^ 2 - 1) := by
    have h1 := Real.log_le_sub_one_of_pos
      (div_pos (by positivity : (0:ℝ) < (n:ℝ)^2) hnsq_sub)
    have h2 : (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) - 1 = 1 / ((n : ℝ) ^ 2 - 1) := by
      field_simp; ring
    have h3 : Real.log ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) ≤ 1 / ((n : ℝ) ^ 2 - 1) := by
      linarith
    calc (n : ℝ) * Real.log ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1))
      ≤ (n : ℝ) * (1 / ((n : ℝ) ^ 2 - 1)) :=
        mul_le_mul_of_nonneg_left h3 (le_of_lt hn_pos)
      _ = (n : ℝ) / ((n : ℝ) ^ 2 - 1) := by ring
  have hstep2 : Real.log (((n : ℝ) - 1) / ((n : ℝ) + 1)) ≤ -2 / (n : ℝ) := by
    have h_pos_frac : (0 : ℝ) < 2 / ((n : ℝ) - 1) := by positivity
    have h_log_lb := Real.lt_log_one_add_of_pos h_pos_frac
    have h_simp : 2 * (2 / ((n : ℝ) - 1)) / (2 / ((n : ℝ) - 1) + 2) = 2 / (n : ℝ) := by
      field_simp; ring
    rw [h_simp] at h_log_lb
    have h_ratio : (1 : ℝ) + 2 / ((n : ℝ) - 1) = ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
      field_simp; ring
    rw [h_ratio] at h_log_lb
    have h_eq : ((n : ℝ) - 1) / ((n : ℝ) + 1) = (((n : ℝ) + 1) / ((n : ℝ) - 1))⁻¹ := by
      rw [inv_div]
    rw [h_eq, Real.log_inv]
    have h : -(2 / (n : ℝ)) = -2 / (n : ℝ) := by ring
    rw [← h]
    exact le_of_lt (neg_lt_neg h_log_lb)
  have hstep3 : (n : ℝ) / ((n : ℝ) ^ 2 - 1) + (-2 / (n : ℝ)) ≤ -1 / ((n : ℝ) + 1) := by
    have h_eq : (n : ℝ) / ((n : ℝ) ^ 2 - 1) + (-2 / (n : ℝ)) - (-1 / ((n : ℝ) + 1)) =
      (2 - (n : ℝ)) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) := by
      field_simp; ring
    have h_nonpos : (2 - (n : ℝ)) / ((n : ℝ) * ((n : ℝ) ^ 2 - 1)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg
      · linarith
      · apply mul_nonneg (le_of_lt hn_pos) (le_of_lt hnsq_sub)
    linarith
  calc (n : ℝ) * Real.log ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) +
    Real.log (((n : ℝ) - 1) / ((n : ℝ) + 1))
    ≤ (n : ℝ) / ((n : ℝ) ^ 2 - 1) + (-2 / (n : ℝ)) := add_le_add hstep1 hstep2
    _ ≤ -1 / ((n : ℝ) + 1) := hstep3



/--
[ellipsoid_volume_ratio_le_exp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Ellipsoid/VolumeContraction.lean)
-/
@[path]
private lemma ellipsoid_volume_ratio_le_exp
  {n : ℕ}
  {D : Matrix (Fin n) (Fin n) ℝ}
  {a : Fin n → ℝ}
-- given
  (hn : 1 < n)
  (hD : D.PosDef)
  (ha : a ≠ 0) :
-- imply
  ((updateMatrix D a).det / D.det) ^ ((1 : ℝ) / 2) ≤ Real.exp (-1 / (2 * ((n : ℝ) + 1))) := by
-- proof
  have hdet_eq := updateMatrix_det_ratio (D := D) (a := a) hn hD ha
  have hbound := volume_ratio_numerical_bound hn
  have hx : 0 ≤ (updateMatrix D a).det / D.det := by
    rw [hdet_eq]
    apply mul_nonneg
    · apply pow_nonneg
      apply div_nonneg
      · positivity
      · have hsq : (1 : ℝ) < (n : ℝ) ^ 2 := by
          have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          nlinarith
        linarith
    · apply div_nonneg
      · have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        linarith
      · have : (0 : ℝ) < (n : ℝ) := by positivity
        linarith
  rw [hdet_eq]
  have hstep1 : ((↑n ^ 2 / (↑n ^ 2 - 1)) ^ n * ((↑n - 1) / (↑n + 1))) ^ ((1 : ℝ) / 2) ≤
      (Real.exp (-1 / ((n : ℝ) + 1))) ^ ((1 : ℝ) / 2) := by
    apply Real.rpow_le_rpow
    · rwa [← hdet_eq]
    · exact hbound
    · positivity
  have hstep2 : (Real.exp (-1 / ((n : ℝ) + 1))) ^ ((1 : ℝ) / 2) =
      Real.exp (-1 / (2 * ((n : ℝ) + 1))) := by
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm]
    congr 1
    field_simp
  linarith [hstep1, hstep2]



-- created on 2026-10-23


-- created on 2026-10-23
-- created on 2026-10-23
