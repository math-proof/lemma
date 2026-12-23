import Lemma.Bool.EqCast.of.SEq
import Lemma.List.Swap.eq.Permute__Neg1.of.GtLength
import Lemma.Tensor.GetCast.as.Get.of.Eq.GtLength_0
import Lemma.Tensor.GetPermute__Neg.as.Select.of.GtGet.GtLength_0
import Lemma.Tensor.T.as.Permute__Neg1.of.GtLength_0
open Bool List Tensor


@[path]
private lemma main
-- given
  (X : Tensor α [m, n])
  (i : Fin n) :
-- imply
  Xᵀ.get i = X.select ⟨1, by grind⟩ i := by
-- proof
  rw [T.eq.Cast_Permute__Neg1.of.GtLength_0 (by grind)]
  have h_swap := Swap.eq.Permute__Neg1.of.GtLength (s := [m, n]) (i := 0) (by grind)
  have h_swap' := h_swap
  simp at h_swap
  erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (by simp) (by simp; grind) (i := ⟨i, by simp; grind⟩)]
  apply EqCast.of.SEq
  erw [GetPermute__Neg.eq.Cast_Select.of.GtGet.GtLength_0 (by grind) (by simp)]
  apply SEqCast.of.SEq.Eq (by simp; grind)
  rfl

@[path]
private lemma ndarray
-- given
  (X : NDArray α [m, n])
  (i : Fin n) :
-- imply
  X.T.get i = X.select ⟨1, by grind⟩ i := by
-- proof
  have h_swap := Swap.eq.Permute__Neg1.of.GtLength (s := [m, n]) (i := 0) (by grind)
  simp at h_swap
  change X.T.get ⟨i.1, by simp [NDArray.length]⟩ = X.select ⟨1, by grind⟩ ⟨i.1, by simp⟩
  apply (SEq.is.Eq _ _).mp
  apply SEq.trans
  ·
    exact EqTFnS.of.Eq.GtLength.ndarray_tensor (A := X.T)
      (B := X.permute ⟨1, by grind⟩ (-1)) (i := i.1)
      (by simp [NDArray.length])
      (T.as.Permute__Neg1.of.GtLength_0.ndarray (by grind) X)
      (fun s X i => X.get i)
  ·
    apply SEq.trans (SEq.of.Eq (GetPermute__Neg.eq.Cast_Select.of.GtGet.GtLength_0.ndarray
      (s := [m, n]) (i := ⟨1, by grind⟩) (d := 1) (by grind) (by simp) X ⟨i.1, by simp⟩))
    apply SEqCast.of.SEq.Eq (by simp; grind)
    rfl


-- created on 2026-07-23
-- updated on 2026-12-22
