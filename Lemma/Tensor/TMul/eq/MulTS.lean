import Lemma.List.EqSwap.of.LeLength_1
import Lemma.List.Swap.eq.Permute__Neg1.of.GtLength
import Lemma.Tensor.PermuteMul.eq.MulPermuteS__Neg.of.GtLength_Add
import Lemma.Tensor.SEqT.of.LeLength_1
open Bool List Nat Tensor


@[path]
private lemma main
  [Mul α]
-- given
  (X Y : Tensor α s) :
-- imply
  (X * Y)ᵀ = Xᵀ * Yᵀ := by
-- proof
  if h : s.length ≥ 2 then
    rw [T.eq.Cast_Permute__Neg1.of.GtLength_0 (by grind)]
    conv_rhs => rw [T.eq.Cast_Permute__Neg1.of.GtLength_0 (by grind)]
    conv_rhs =>
      arg 2
      rw [T.eq.Cast_Permute__Neg1.of.GtLength_0 (by grind)]
    have h_permute := Permute__Neg1.eq.Swap.of.GtLength (by simp; grind) (i := s.length - 2) (s := s)
    simp [AddSub.eq.Sub_Sub.of.Ge.Ge h (show 2 ≥ 1 by grind)] at h_permute
    rw [MulCastS.eq.Cast_Mul.of.Eq (by rw [← h_permute])]
    apply Cast.of.SEq.Eq h_permute
    have h_permute_mul := PermuteMul.eq.MulPermuteS__Neg.of.GtLength_Add
      (i := s.length - 2)
      (d := 1)
      (by grind)
      X Y
    simp at h_permute_mul
    have h_permute_mul := SEq.of.Eq h_permute_mul
    have h_all : ∀ A : Tensor α s, A.permute ⟨s.length - 2 + 1, by grind⟩ (-1) ≃ A.permute ⟨s.length - 1, by grind⟩ (-1) := by
      intro A
      apply SEqPermuteS.of.SEq.Eq.Eq.GtLength
      ·
        grind
      ·
        rfl
      ·
        rfl
    apply (h_permute_mul.symm.trans (h_all (X * Y))).symm.trans
    apply SEqMulS.of.SEq.SEq
    repeat apply h_all
  else
    have h : s.length ≤ 1 := by omega
    rw [T.eq.Cast.of.LeLength_1 h]
    conv_rhs => rw [T.eq.Cast.of.LeLength_1 h]
    conv_rhs =>
      arg 2
      rw [T.eq.Cast.of.LeLength_1 h]
    rw [MulCastS.eq.Cast_Mul.of.Eq (by rw [EqSwap.of.LeLength_1 h])]

@[path]
private lemma ndarray
  [Mul α]
-- given
  (X Y : NDArray α s) :
-- imply
  (X * Y).T = X.T * Y.T := by
-- proof
  if h : s.length ≥ 2 then
    rw [T.eq.Cast_Permute__Neg1.of.GtLength_0.ndarray (by grind)]
    conv_rhs => rw [T.eq.Cast_Permute__Neg1.of.GtLength_0.ndarray (by grind)]
    conv_rhs =>
      arg 2
      rw [T.eq.Cast_Permute__Neg1.of.GtLength_0.ndarray (by grind)]
    have h_permute := Permute__Neg1.eq.Swap.of.GtLength (by simp; grind) (i := s.length - 2) (s := s)
    simp [AddSub.eq.Sub_Sub.of.Ge.Ge h (show 2 ≥ 1 by grind)] at h_permute
    rw [MulCastS.eq.Cast_Mul.of.Eq.ndarray (by rw [← h_permute])]
    apply Cast.of.SEq.Eq h_permute
    have h_permute_mul := PermuteMul.eq.MulPermuteS__Neg.of.GtLength_Add.ndarray
      (i := s.length - 2)
      (d := 1)
      (by grind)
      X Y
    simp at h_permute_mul
    have h_permute_mul := SEq.of.Eq h_permute_mul
    have h_all : ∀ A : NDArray α s, A.permute ⟨s.length - 2 + 1, by grind⟩ (-1) ≃ A.permute ⟨s.length - 1, by grind⟩ (-1) := by
      intro A
      apply SEqPermuteS.of.SEq.Eq.Eq.GtLength.ndarray
      ·
        grind
      ·
        rfl
      ·
        rfl
    apply (h_permute_mul.symm.trans (h_all (X * Y))).symm.trans
    exact Vector.SEq.SEq.SEq.SEqBFnS (h_all _) (h_all _) (fun A B => A * B)
  else
    have h : s.length ≤ 1 := by omega
    rw [T.eq.Cast.of.LeLength_1.ndarray h]
    conv_rhs => rw [T.eq.Cast.of.LeLength_1.ndarray h]
    conv_rhs =>
      arg 2
      rw [T.eq.Cast.of.LeLength_1.ndarray h]
    rw [MulCastS.eq.Cast_Mul.of.Eq.ndarray (by rw [EqSwap.of.LeLength_1 h])]


-- created on 2026-07-22
-- updated on 2026-12-24
