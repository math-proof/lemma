import Lemma.List.EqConsGet_0Tail.GtLength
import Lemma.List.Take.eq.Cons_TailTake.of.Gt_0.GtLength_0
import Lemma.Tensor.Einsum.as.Tensordot.of.GeLength_2.GeLength_2
import Lemma.Tensor.GetResize.as.ResizeGet.of.GtGet_0.GtVal_0
import Lemma.Tensor.GetTensordot.as.TensordotGetS.of.Length.GtLength_0
import Lemma.Tensor.GtLengthEinsum.of.GeLengthS.GeLength_2
import Lemma.Tensor.SEqTensordotS.of.SEq.SEq.Eq.Eq
open Bool List Tensor Vector
set_option maxHeartbeats 500000
attribute [local irreducible] List.prod


/--
attribute generated:
- [path](?lemma=Tensor.GetEinsum.as.EinsumGetS.of.Length.GtLength_2)
- [fin](?lemma=Tensor.GetEinsum.as.EinsumGetS.of.Length.GtLength_2.fin)
- [cast](?lemma=Tensor.GetEinsum.eq.Cast_EinsumGetS.of.Length.GtLength_2)
- [cast.fin](?lemma=Tensor.GetEinsum.eq.Cast_EinsumGetS.of.Length.GtLength_2.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h_s : s.length > 2)
  (h_len : s.length = s'.length)
  (X : Tensor α s)
  (Y : Tensor α s')
  (i : Fin (s[0] ⊓ s'[0])) :
-- imply
  let X' := cast (congrArg (Tensor α) (EqConsGet_0Tail.GtLength h_s).symm) X
  let Y' := cast (congrArg (Tensor α) (EqConsGet_0Tail.GtLength (h_len ▸ h_s)).symm) Y
  have : i < s[0] := by grind
  have : i < s'[0] := by grind
  (X.einsum Y)[i]'(GtLengthEinsum.of.GeLengthS.GeLength_2 (by grind) (by grind) X Y ⟨i, by grind⟩) ≃ X'[i].einsum Y'[i] := by
-- proof
  intros X' Y'
  have h_i : i < X'.length := by
    simp only [X', Tensor.length]
    omega
  have h_i' : i < Y'.length := by
    simp only [Y', Tensor.length]
    omega
  simp only [GetElem.getElem]
  have h_cast := Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2 (by grind) (by grind) X Y
  erw [Get.of.Eq.GtLength_0 (by grind [List.matmul_shape]) h_cast ⟨i, by grind [List.matmul_shape, List.broadcast_shape]⟩]
  erw [Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2 (by grind) (by grind) (X'.get ⟨i, h_i⟩) (Y'.get ⟨i, h_i'⟩)]
  rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin (by grind [List.matmul_shape, List.broadcast_shape]) (by grind [List.matmul_shape, List.broadcast_shape])]
  apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by grind [List.matmul_shape, List.broadcast_shape]) (by grind [List.matmul_shape, List.broadcast_shape])
  simp
  erw [GetTensordot.eq.Cast_TensordotGetS.of.Length.GtLength_0.fin (i := ⟨i, by grind⟩) (by grind) (by grind)]
  simp
  apply SEqCast.of.SEq.Eq
  ·
    simp [List.broadcast_shape]
    split_ifs <;>
    ·
      simp
      grind
  ·
    simp [X', Y']
    have h_length_tail : s.tail.length ≥ 2 := by grind
    erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by grind⟩) (by grind)]
    apply SEqTensordotS.of.SEq.SEq.Eq.Eq (by grind) (by grind)
    ·
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by grind) (by simp)
      erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by grind⟩) (by grind) (by simp)]
      apply SEqCast.of.SEq.Eq (by simp)
      rw [GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin (i := i) (by grind) (by grind)]
      apply SEqCast.of.SEq.Eq (by simp)
      apply SEqResizeS.of.SEq.Val.Eq (by grind) (by grind)
      apply SEq_Cast.of.SEq.Eq (by grind [EqAppendTake__ListGet.of.GeLength_2 h_length_tail])
      erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by grind⟩) (by grind) (by rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)])]
      apply SEqCast.of.SEq.Eq (by rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)])
      conv_rhs => erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by grind⟩) (by grind) (by rw [EqConsGet_0Tail.GtLength h_s])]
      apply SEq_Cast.of.SEq.Eq (by grind)
      rfl
      simp
      rw [Cons_Append.eq.AppendCons]
      congr 1
      apply Take.eq.Cons_TailTake.of.Gt_0.GtLength_0
      grind
    ·
      erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by grind⟩) (by grind) _]
      ·
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by grind) (by grind)
        erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by grind⟩) (by grind) (by grind)]
        apply SEqCast.of.SEq.Eq (by grind)
        rw [GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin (i := i) (by grind) (by grind)]
        apply SEqCast.of.SEq.Eq (by grind)
        apply SEqResizeS.of.SEq.Val.Eq (by grind) (by grind)
        apply SEq_Cast.of.SEq.Eq (by erw [EqAppendTake__ListGet.of.GeLength_2 (by grind)]; simp)
        erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by grind⟩) (by grind) (by rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)])]
        apply SEqCast.of.SEq.Eq (by rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)])
        conv_rhs => erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by grind⟩) (by grind) (by rw [EqConsGet_0Tail.GtLength_0 (by grind)])]
        apply SEq_Cast.of.SEq.Eq (by grind)
        rfl
      ·
        rw [Cons_Append.eq.AppendCons]
        congr 1
        simp
        apply Take.eq.Cons_TailTake.of.Gt_0.GtLength_0
        grind

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h_s : s.length > 2)
  (h_len : s.length = s'.length)
  (X : NDArray α s)
  (Y : NDArray α s')
  (i : Fin (s[0] ⊓ s'[0])) :
-- imply
  let X' := cast (congrArg (NDArray α) (EqConsGet_0Tail.GtLength h_s).symm) X
  let Y' := cast (congrArg (NDArray α) (EqConsGet_0Tail.GtLength (h_len ▸ h_s)).symm) Y
  have : i < s[0] := by grind
  have : i < s'[0] := by grind
  (X.einsum Y)[i]'(GtLengthEinsum.of.GeLengthS.GeLength_2.ndarray (by grind) (by grind) X Y ⟨i, by grind⟩) ≃ X'[i].einsum Y'[i] := by
-- proof
  intros X' Y'
  have h_i : i < X'.length := by
    simp only [NDArray.length]
    omega
  have h_i' : i < Y'.length := by
    simp only [NDArray.length]
    omega
  simp only [GetElem.getElem]
  have h_cast := Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2.ndarray (by grind) (by grind) X Y
  erw [Get.of.Eq.GtLength_0.ndarray (by grind [List.matmul_shape]) h_cast ⟨i, by grind [List.matmul_shape, List.broadcast_shape]⟩]
  erw [Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2.ndarray (by grind) (by grind) (X'.get ⟨i, h_i⟩) (Y'.get ⟨i, h_i'⟩)]
  rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray_right (by grind [List.matmul_shape, List.broadcast_shape]) (by grind [List.matmul_shape, List.broadcast_shape])]
  apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by grind [List.matmul_shape, List.broadcast_shape]) (by grind [List.matmul_shape, List.broadcast_shape])
  simp
  erw [GetTensordot.eq.Cast_TensordotGetS.of.Length.GtLength_0.fin.ndarray (i := ⟨i, by grind⟩) (by grind) (by grind)]
  simp
  apply SEqCast.of.SEq.Eq
  ·
    simp [List.broadcast_shape]
    split_ifs <;>
    ·
      simp
      grind
  ·
    simp [X', Y']
    have h_length_tail : s.tail.length ≥ 2 := by grind
    erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray (i := ⟨i, by grind⟩) (by grind)]
    apply SEqTensordotS.of.SEq.SEq.Eq.Eq.ndarray (by grind) (by grind)
    ·
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by grind) (by simp)
      erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray (i := ⟨i, by grind⟩) (by grind) (by simp)]
      apply SEqCast.of.SEq.Eq (by simp)
      rw [GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin.ndarray (i := i) (by grind) (by grind)]
      apply SEqCast.of.SEq.Eq (by simp)
      apply SEqResizeS.of.SEq.Val.Eq.ndarray (by grind) (by grind)
      apply SEq_Cast.of.SEq.Eq (by grind [EqAppendTake__ListGet.of.GeLength_2 h_length_tail])
      erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray (i := ⟨i, by grind⟩) (by grind) (by rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)])]
      apply SEqCast.of.SEq.Eq (by rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)])
      conv_rhs => erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray (i := ⟨i, by grind⟩) (by grind) (by rw [EqConsGet_0Tail.GtLength h_s])]
      apply SEq_Cast.of.SEq.Eq (by grind)
      rfl
      simp
      rw [Cons_Append.eq.AppendCons]
      congr 1
      apply Take.eq.Cons_TailTake.of.Gt_0.GtLength_0
      grind
    ·
      erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray (i := ⟨i, by grind⟩) (by grind) _]
      ·
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by grind) (by grind)
        erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray (i := ⟨i, by grind⟩) (by grind) (by grind)]
        apply SEqCast.of.SEq.Eq (by grind)
        rw [GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin.ndarray (i := i) (by grind) (by grind)]
        apply SEqCast.of.SEq.Eq (by grind)
        apply SEqResizeS.of.SEq.Val.Eq.ndarray (by grind) (by grind)
        apply SEq_Cast.of.SEq.Eq (by erw [EqAppendTake__ListGet.of.GeLength_2 (by grind)]; simp)
        erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray (i := ⟨i, by grind⟩) (by grind) (by rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)])]
        apply SEqCast.of.SEq.Eq (by rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)])
        conv_rhs => erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray (i := ⟨i, by grind⟩) (by grind) (by rw [EqConsGet_0Tail.GtLength_0 (by grind)])]
        apply SEq_Cast.of.SEq.Eq (by grind)
        rfl
      ·
        rw [Cons_Append.eq.AppendCons]
        congr 1
        simp
        apply Take.eq.Cons_TailTake.of.Gt_0.GtLength_0
        grind


-- created on 2026-07-20
-- updated on 2026-12-28
