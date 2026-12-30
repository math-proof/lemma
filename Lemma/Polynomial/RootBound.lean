module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Algebra.Polynomial.RootBound
open Polynomial


/--
[aeval_lt_l1Norm_of_monic_of_aeval_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Algebra/Polynomial/RootBound.lean)
-/
@[path]
private lemma main
  [Field K] [Field L] [Algebra K L] [FaithfulSMul K L]
  {v : AbsoluteValue K ℝ}
  {w : AbsoluteValue L ℝ} [AbsoluteValue.LiesOver w v]
  {f : Polynomial K}
  {α : L}
-- given
  (h_f : f.Monic)
  (h_root : aeval α f = 0) :
-- imply
  w α < l1Norm v f := by
-- proof
  have h_compat : ∀ x : K, w (algebraMap K L x) = v x := fun x =>
    DFunLike.congr_fun (AbsoluteValue.LiesOver.under_eq w v) x
  obtain h_small | h_big := lt_or_ge (w α) 1
  ·
    exact h_small.trans_le (one_le_l1Norm_of_monic v f h_f)
  ·
    have h_root2 : eval₂ (algebraMap K L) α f = 0 := by
      simpa [aeval_def] using h_root
    rw [eval₂_eq_sum_range, Finset.sum_range_succ] at h_root2
    simp only [← Nat.Iio_eq_range] at h_root2
    have h_lead : algebraMap K L (f.coeff f.natDegree) * α ^ f.natDegree =
        α ^ f.natDegree := by
      rw [h_f.coeff_natDegree, map_one, one_mul]
    rw [h_lead] at h_root2
    have h_pow : α ^ f.natDegree =
        -∑ i < f.natDegree, algebraMap K L (f.coeff i) * α ^ i :=
      eq_neg_of_add_eq_zero_right h_root2
    have h_triangle : w α ^ f.natDegree ≤
        ∑ i < f.natDegree, v (f.coeff i) * w α ^ i :=
      calc
        _ = w (α ^ f.natDegree) := (w.map_pow α f.natDegree).symm
        _ = w (∑ i < f.natDegree, algebraMap K L (f.coeff i) * α ^ i) := by
          rw [h_pow, AbsoluteValue.map_neg]
        _ ≤ ∑ i < f.natDegree, w (algebraMap K L (f.coeff i) * α ^ i) := w.sum_le _ _
        _ = ∑ i < f.natDegree, v (f.coeff i) * w α ^ i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [w.map_mul, w.map_pow, h_compat]
    have h_sum : ∑ i < f.natDegree, v (f.coeff i) * w α ^ i ≤
        (∑ i < f.natDegree, v (f.coeff i)) * w α ^ (f.natDegree - 1) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (v.nonneg _)
      apply pow_le_pow_right₀ h_big
      simp only [Finset.mem_Iio] at hi
      omega
    have h_main : w α ^ f.natDegree ≤
        (∑ i < f.natDegree, v (f.coeff i)) * w α ^ (f.natDegree - 1) :=
      h_triangle.trans h_sum
    obtain h_zero | h_pos := Nat.eq_zero_or_pos f.natDegree
    ·
      rw [h_zero] at h_main
      simp at h_main
      linarith
    ·
      have h_posW : 0 < w α := lt_of_lt_of_le zero_lt_one h_big
      have h_pow_pos : 0 < w α ^ (f.natDegree - 1) := pow_pos h_posW _
      have h_split : w α ^ f.natDegree = w α ^ (f.natDegree - 1) * w α := by
        conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ f.natDegree from h_pos), pow_succ]
      have h_le_S : w α ≤ ∑ i < f.natDegree, v (f.coeff i) := by
        rw [mul_comm (∑ i < f.natDegree, v (f.coeff i))] at h_main
        exact le_of_mul_le_mul_left (by rwa [← h_split]) h_pow_pos
      have h_L1 := l1Norm_eq_sum_range_add_one_of_monic v f h_f
      rw [h_L1]
      simp only [← Nat.Iio_eq_range]
      linarith


-- created on 2026-10-20
-- updated on 2026-12-29
