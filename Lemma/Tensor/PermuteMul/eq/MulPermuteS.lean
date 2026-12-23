import Lemma.Bool.SEq.is.EqCast.of.Eq
import Lemma.Tensor.Cast_Mul.eq.MulCastS.of.Eq
import Lemma.Tensor.Eq.is.All_EqGetS.of.GtLength_0
import Lemma.Tensor.GetMul.eq.MulGetS.of.GtGet_0.GtLength_0
import Lemma.Tensor.GetPermute.as.PermuteGet.of.GtGet_0.LtAdd_1Length
import Lemma.Tensor.PermuteHeadMul.eq.MulPermuteHeadS
import Lemma.Tensor.SEqMulS.of.SEq.SEq
open Bool List Nat Tensor Fin


@[path]
private lemma main
  [Mul α]
-- given
  (h_i : s.length > i)
  (A B : Tensor α s)
  (d : ℕ) :
-- imply
  (A * B).permute ⟨i, h_i⟩ d = A.permute ⟨i, h_i⟩ d * B.permute ⟨i, h_i⟩ d := by
-- proof
  have h_s := Gt_0 ⟨i, h_i⟩
  induction i generalizing s A B d with
  | zero =>
    rw [@Tensor.Permute.eq.Ite]
    simp
    split_ifs with h_d h_d h_d
    ·
      subst h_d
      have h_all := SEqPermute (i := ⟨0, h_i⟩) (s := s) (α := α)
      have h_A := h_all A
      have h_B := h_all B
      have h_A_mul_B := SEqMulS.of.SEq.SEq h_A h_B
      apply Eq.of.SEq
      symm
      apply h_A_mul_B.trans
      have h_s := Eq_Permute ⟨0, h_i⟩
      rw [Cast_Mul.eq.MulCastS.of.Eq h_s]
      apply SEq.of.EqCast.Eq (h := h_s)
      rw [Cast_Mul.eq.MulCastS.of.Eq h_s]
    ·
      simp [@Tensor.Permute.eq.Ite]
      split_ifs
      rw [PermuteHeadMul.eq.MulPermuteHeadS]
      rw [Cast_Mul.eq.MulCastS.of.Eq]
      rw [Permute_0.eq.AppendRotateTake___Drop.of.GtLength_0]
    ·
      omega
    ·
      omega
  | succ i ih =>
    apply Eq.of.All_EqGetS.GtLength_0 (h := by simpa)
    intro t
    have h_t := t.isLt
    rw [GetMul.eq.MulGetS.of.GtGet_0.GtLength_0.fin _ h_t]
    simp [GetPermute.eq.Get.of.Gt (by simp) d (s := s) (i := ⟨i + 1, h_i⟩) (j := 0)] at h_t
    have h_all := GetPermute.as.PermuteGet.of.GtGet_0.LtAdd_1Length (s := s) (i := i) (k := t) h_i h_t (d := d) (α := α)
    have h_A := h_all A
    have h_B := h_all B
    have h_A_mul_B := SEqMulS.of.SEq.SEq h_A h_B
    apply Eq.of.SEq
    symm
    apply h_A_mul_B.trans
    rw [← ih (s := s.tail) (by grind) (A.get ⟨t, by grind⟩) (B.get ⟨t, by grind⟩) d (by grind)]
    have h_AB := h_all (A * B)
    simp [GetMul.eq.MulGetS.of.GtGet_0.GtLength_0.fin _ h_t] at h_AB
    exact h_AB.symm

@[path]
private lemma ndarray
  [Mul α]
-- given
  (h_i : s.length > i)
  (A B : NDArray α s)
  (d : ℕ) :
-- imply
  (A * B).permute ⟨i, h_i⟩ d = A.permute ⟨i, h_i⟩ d * B.permute ⟨i, h_i⟩ d := by
-- proof
  have h_s := Gt_0 ⟨i, h_i⟩
  induction i generalizing s A B d with
  | zero =>
    rw [@Permute.eq.Ite.ndarray]
    simp
    split_ifs with h_d h_d h_d
    ·
      subst h_d
      simpa [NDArray.permute] using
        (Cast_Mul.eq.MulCastS.of.Eq.ndarray ((EqPermute (s := s) ⟨0, h_i⟩).symm) A B)
    ·
      simp [@Permute.eq.Ite.ndarray]
      split_ifs
      rw [PermuteHeadMul.eq.MulPermuteHeadS.ndarray]
      rw [Cast_Mul.eq.MulCastS.of.Eq.ndarray]
      rw [Permute_0.eq.AppendRotateTake___Drop.of.GtLength_0]
    ·
      omega
    ·
      omega
  | succ i ih =>
    apply Eq.of.All_EqGetS.GtLength_0.ndarray (h := by simpa)
    intro t
    have h_t := t.isLt
    change ((A * B).permute ⟨i + 1, h_i⟩ ↑d).get ⟨↑t, _⟩ =
      (A.permute ⟨i + 1, h_i⟩ ↑d * B.permute ⟨i + 1, h_i⟩ ↑d)[(↑t : ℕ)]'(by rwa [Length.eq.Get_0.of.GtLength_0.ndarray (h := by simpa)])
    rw [GetMul.eq.MulGetS.of.GtGet_0.GtLength_0.ndarray _ h_t]
    simp [GetPermute.eq.Get.of.Gt (by simp) d (s := s) (i := ⟨i + 1, h_i⟩) (j := 0)] at h_t
    have h_all := GetPermute.as.PermuteGet.of.GtGet_0.LtAdd_1Length.ndarray (s := s) (i := i) (k := t) h_i h_t (d := d) (α := α)
    have h_A := h_all A
    have h_B := h_all B
    have h_A_mul_B := Vector.SEq.SEq.SEq.SEqBFnS (V := fun k => NDArray α k) h_A h_B (· * ·)
    apply Eq.of.SEq
    symm
    apply h_A_mul_B.trans
    rw [← ih (s := s.tail) (by grind) (A.get ⟨t, by grind⟩) (B.get ⟨t, by grind⟩) d (by grind)]
    have h_AB := h_all (A * B)
    have h_get_mul := GetMul.eq.MulGetS.of.GtGet_0.GtLength_0.ndarray (s := s) h_s h_t A B
    simp only [GetElem.getElem] at h_get_mul
    symm
    rwa [h_get_mul] at h_AB


-- created on 2025-12-01
-- updated on 2026-12-23
