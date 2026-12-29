import Lemma.List.Cons_Append_List.eq.AppendTake_Length
import Lemma.List.TakeTake.eq.Take.of.Gt
import Lemma.Tensor.Einsum.as.Tensordot.of.GeLength_2.GeLength_2
import Lemma.Tensor.GetResize.as.ResizeGet.of.GtGet_0.GtVal_0
import Lemma.Tensor.GetTensordot.as.MatmulGet.of.GtLengthS
import Lemma.Tensor.GtLengthDot.of.GeLengthS
import Lemma.Tensor.ReshapeCast.eq.Reshape.of.Prod.Eq
import Lemma.Tensor.SEqMatmulS.of.SEq.SEq.Eq.Eq
import Lemma.Tensor.SEqReshape.of.Eq
import Lemma.Tensor.SEqResizeS.of.SEq.Val.Eq
import Lemma.Tensor.Tensordot.eq.Matmul.of.Length
open Bool List Tensor Vector
set_option maxHeartbeats 500000


private lemma gt_case
  [Mul α] [Add α] [Zero α]
  (h_s : sₜ.length > s'ₜ.length)
  (h_gt : sₜ.length > s'ₜ.length + 1)
  (X : Tensor α (n :: (sₐ :: sₜ ++ [k])))
  (Y : Tensor α (s'ₐ :: s'ₜ ++ [n', k']))
  (i : Fin n) :
  (X.einsum Y)[i]'(GtLengthDot.of.GeLengthS (by grind) X Y i) ≃ X[i].einsum Y := by
  have := h_gt
  simp [GetElem.getElem]
  have h_batch : (n :: sₐ :: sₜ).length > (s'ₐ :: s'ₜ).length := by
    simp only [List.length_cons]
    have h_tail : sₜ.length ≥ s'ₜ.length := by omega
    omega
  have h_min_length : sₜ.length ⊓ (sₜ.length + 1 + 1) = sₜ.length := by omega
  have := Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2 (by simp) (by simp) X Y
  erw [Get.of.Eq.GtLength_0 (by simp [List.matmul_shape]) this ⟨i, by
    rw [← Length.eq.Get_0.of.GtLength_0 (by simp [List.matmul_shape])]
    exact GtLengthDot.of.GeLengthS (by grind) X Y i⟩]
  conv_rhs => erw [Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2 (by simp) (by simp)]
  simp
  apply SEq_Cast.of.SEq.Eq (by simp [List.matmul_shape, List.broadcast_shape])
  rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by simp [List.broadcast_shape]; split_ifs <;> simp_all⟩) (by simp) (by simp [List.broadcast_shape, List.matmul_shape])]
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape, List.matmul_shape])
  simp
  erw [GetTensordot.eq.Cast_MatmulGet.of.GtLengthS.fin (by simp; grind) _ _ ⟨i, by simp⟩]
  apply SEqCast.of.SEq.Eq
  ·
    simp [List.broadcast_shape]
    split_ifs with h h h h h h h h
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      simp [h_min_length]
      rw [TailAppend.eq.AppendTail.of.GtLength_0 (by simp; omega)]
      rw [Append_Append.eq.AppendAppend]
      congr 1
      repeat rw [TakeCons.eq.Cons_Take.of.Gt_0 (by grind)]
      repeat rw [TakeTake.eq.Take.of.Gt (by grind)]
      simp
      repeat rw [TakeAppend.eq.Take.of.GeLength (by grind)]
      rw [Take.eq.TakeTake.of.Gt (i := sₜ.length - 1) (j := sₜ.length - (s'ₜ.length + 1) - 1) (by grind)]
      rw [ZipWith__Append.eq.AppendZipWithS]
      rw [TakeTake.eq.Take.of.Gt (by grind)]
      simp
      congr 1
      congr 1
      repeat rw [DropCons.eq.Drop_Sub_1.of.Gt_0 (by grind)]
      congr 1
    ·
      omega
  ·
    rw [Tensordot.eq.Cast_Matmul.of.GtLengthS]
    apply SEq_Cast.of.SEq.Eq
    ·
      simp [List.broadcast_shape]
      split_ifs with h h h h h h h h
      ·
        omega
      ·
        omega
      ·
        omega
      ·
        omega
      ·
        omega
      ·
        omega
      ·
        omega
      ·
        simp [h_min_length]
        rw [Append_Append.eq.AppendAppend]
        repeat rw [TakeCons.eq.Cons_Take.of.Gt_0 (by grind)]
        repeat rw [TakeTake.eq.Take.of.Gt (by grind)]
        simp
        repeat rw [TakeAppend.eq.Take.of.GeLength (by grind)]
        rw [Take.eq.TakeTake.of.Gt (i := sₜ.length - 1) (j := sₜ.length - (s'ₜ.length + 1) - 1) (by grind)]
        rw [ZipWith__Append.eq.AppendZipWithS]
        rw [TakeTake.eq.Take.of.Gt (by grind)]
        simp
        congr 1
        rw [DropCons.eq.Drop_Sub_1.of.Gt_0 (by grind)]
      ·
        simp
        omega
    ·
      apply SEqMatmulS.of.SEq.SEq.Eq.Eq (by simp) (by rfl) (by simp; grind)
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
      rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by grind⟩) (by simp) (by simp)]
      apply SEqCast.of.SEq.Eq (by simp)
      simp
      rw [GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin (by simp) (by grind)]
      simp
      apply SEqCast.of.SEq.Eq (by simp)
      apply SEqResizeS.of.SEq.Val.Eq (by simp) (by simp)
      have h_cons := Cons_Append_List.eq.AppendTake_Length sₜ sₐ k k
      erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by grind⟩) (by grind) (by simpa)]
      ·
        simp
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simpa) (by simpa)
        rfl
      ·
        apply SEqReshapeS.of.Eq.Eq.Dvd (by simp) (by simp) (by rfl)
    ·
      simp
      grind

private lemma ndarray_gt_case
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : sₜ.length > s'ₜ.length)
  (h_gt : sₜ.length > s'ₜ.length + 1)
  (X : NDArray α (n :: (sₐ :: sₜ ++ [k])))
  (Y : NDArray α (s'ₐ :: s'ₜ ++ [n', k']))
  (i : Fin n) :
-- imply
  (X.einsum Y)[i]'(GtLengthDot.of.GeLengthS.ndarray (by grind) X Y i) ≃ X[i].einsum Y := by
-- proof
  have := h_gt
  have := h_s
  simp [GetElem.getElem]
  have h_batch : (n :: sₐ :: sₜ).length > (s'ₐ :: s'ₜ).length := by
    simp only [List.length_cons]
    have h_tail : sₜ.length ≥ s'ₜ.length := by omega
    omega
  have h_min_length : sₜ.length ⊓ (sₜ.length + 1 + 1) = sₜ.length := by omega
  have := Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2.ndarray (by simp) (by simp) X Y
  erw [Get.of.Eq.GtLength_0.ndarray (by simp [List.matmul_shape]) this ⟨i, by rw [← Length.eq.Get_0.of.GtLength_0.ndarray (by simp [List.matmul_shape])]; exact GtLengthDot.of.GeLengthS.ndarray (by grind) X Y i⟩]
  conv_rhs => erw [Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2.ndarray (by simp) (by simp)]
  simp
  apply SEq_Cast.of.SEq.Eq (by simp [List.matmul_shape, List.broadcast_shape])
  rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray (i := ⟨i, by simp [List.broadcast_shape]; split_ifs <;> simp_all⟩) (by simp) (by simp [List.broadcast_shape, List.matmul_shape])]
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape, List.matmul_shape])
  simp
  erw [GetTensordot.eq.Cast_MatmulGet.of.GtLengthS.fin.ndarray (by simp; grind) _ _ ⟨i, by simp⟩]
  apply SEqCast.of.SEq.Eq
  ·
    simp [List.broadcast_shape]
    split_ifs with h h h h h h h h
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      simp [h_min_length]
      rw [TailAppend.eq.AppendTail.of.GtLength_0 (by simp; omega)]
      rw [Append_Append.eq.AppendAppend]
      congr 1
      repeat rw [TakeCons.eq.Cons_Take.of.Gt_0 (by grind)]
      repeat rw [TakeTake.eq.Take.of.Gt (by grind)]
      simp
      repeat rw [TakeAppend.eq.Take.of.GeLength (by grind)]
      rw [Take.eq.TakeTake.of.Gt (i := sₜ.length - 1) (j := sₜ.length - (s'ₜ.length + 1) - 1) (by grind)]
      rw [ZipWith__Append.eq.AppendZipWithS]
      rw [TakeTake.eq.Take.of.Gt (by grind)]
      simp
      congr 1
      congr 1
      repeat rw [DropCons.eq.Drop_Sub_1.of.Gt_0 (by grind)]
      congr 1
    ·
      omega
  ·
    rw [Tensordot.eq.Cast_Matmul.of.GtLengthS.ndarray]
    apply SEq_Cast.of.SEq.Eq
    ·
      simp [List.broadcast_shape]
      split_ifs with h h h h h h h h
      ·
        omega
      ·
        omega
      ·
        omega
      ·
        omega
      ·
        omega
      ·
        omega
      ·
        omega
      ·
        simp [h_min_length]
        rw [Append_Append.eq.AppendAppend]
        repeat rw [TakeCons.eq.Cons_Take.of.Gt_0 (by grind)]
        repeat rw [TakeTake.eq.Take.of.Gt (by grind)]
        simp
        repeat rw [TakeAppend.eq.Take.of.GeLength (by grind)]
        rw [Take.eq.TakeTake.of.Gt (i := sₜ.length - 1) (j := sₜ.length - (s'ₜ.length + 1) - 1) (by grind)]
        rw [ZipWith__Append.eq.AppendZipWithS]
        rw [TakeTake.eq.Take.of.Gt (by grind)]
        simp
        congr 1
        rw [DropCons.eq.Drop_Sub_1.of.Gt_0 (by grind)]
      ·
        simp
        omega
    ·
      apply SEqMatmulS.of.SEq.SEq.Eq.Eq.ndarray (by simp) (by rfl) (by simp; grind)
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
      rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray (i := ⟨i, by grind⟩) (by simp) (by simp)]
      apply SEqCast.of.SEq.Eq (by simp)
      simp
      rw [GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin.ndarray (by simp) (by grind)]
      simp
      apply SEqCast.of.SEq.Eq (by simp)
      apply SEqResizeS.of.SEq.Val.Eq.ndarray (by simp) (by simp)
      have h_cons := Cons_Append_List.eq.AppendTake_Length sₜ sₐ k k
      erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray (i := ⟨i, by grind⟩) (by grind) (by simpa)]
      ·
        simp
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simpa) (by simpa)
        rfl
      ·
        apply SEqReshapeS.of.Eq.Eq.Dvd.ndarray (by simp) (by simp) (by rfl)
    ·
      simp
      grind

private lemma eq_case
  [Mul α] [Add α] [Zero α]
  (h_s : sₜ.length > s'ₜ.length)
  (h_eq : sₜ.length = s'ₜ.length + 1)
  (X : Tensor α (n :: (sₐ :: sₜ ++ [k])))
  (Y : Tensor α (s'ₐ :: s'ₜ ++ [n', k']))
  (i : Fin n) :
  (X.einsum Y)[i]'(GtLengthDot.of.GeLengthS (by grind) X Y i) ≃ X[i].einsum Y := by
  simp [GetElem.getElem]
  have h_batch : (n :: sₐ :: sₜ).length > (s'ₐ :: s'ₜ).length := by
    simp only [List.length_cons]
    have h_tail : sₜ.length ≥ s'ₜ.length := by omega
    omega
  have h_min_length : sₜ.length ⊓ (sₜ.length + 1 + 1) = sₜ.length := by omega
  have := Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2 (by simp) (by simp) X Y
  erw [Get.of.Eq.GtLength_0 (by simp [List.matmul_shape]) this ⟨i, by
    rw [← Length.eq.Get_0.of.GtLength_0 (by simp [List.matmul_shape])]
    exact GtLengthDot.of.GeLengthS (by grind) X Y i⟩]
  conv_rhs => erw [Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2 (by simp) (by simp)]
  simp
  apply SEq_Cast.of.SEq.Eq (by simp [List.matmul_shape, List.broadcast_shape])
  rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by simp [List.broadcast_shape]; split_ifs <;> simp_all⟩) (by simp) (by simp [List.broadcast_shape, List.matmul_shape])]
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape, List.matmul_shape])
  simp
  have h_s : sₜ.length = s'ₜ.length + 1 := h_eq
  erw [GetTensordot.eq.Cast_MatmulGet.of.GtLengthS.fin (by simp; grind) _ _ ⟨i, by simp⟩]
  apply SEqCast.of.SEq.Eq
  ·
    simp [List.broadcast_shape]
    split_ifs with h h h h h h h h
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      simp [h_min_length]
      rw [TailAppend.eq.AppendTail.of.GtLength_0 (by simp; omega)]
      rw [Append_Append.eq.AppendAppend]
      repeat rw [TakeCons.eq.Cons_Take.of.Gt_0 (by grind)]
      simp
      repeat rw [TakeAppend.eq.Take.of.GeLength (by grind)]
      conv_rhs =>
        rw [TakeCons.eq.Cons_Take.of.Gt_0 (by grind)]
        rw [DropCons.eq.Drop_Sub_1.of.Gt_0 (by grind)]
      rw [ZipWith__Append.eq.AppendZipWithS]
      simp
      congr 1
    ·
      omega
  ·
    rw [Tensordot.eq.Matmul.of.Length (by simp [h_s]; omega)]
    apply SEqMatmulS.of.SEq.SEq.Eq.Eq (by simp) (by rfl) (by simp; grind)
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by grind⟩) (by simp) (by simp)]
    apply SEqCast.of.SEq.Eq (by simp)
    simp
    rw [GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin (by simp) (by grind) (d := ⟨((n :: sₐ :: (sₜ ++ [k])).take ((sₜ ++ [k]).length + 1 + 1 - 2)).length + 1, by grind⟩)]
    simp
    apply SEqCast.of.SEq.Eq (by simp)
    apply SEqResizeS.of.SEq.Val.Eq (by simp) (by simp)
    have h_cons := Cons_Append_List.eq.AppendTake_Length sₜ sₐ k k
    erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by grind⟩) (by grind) (by simpa)]
    ·
      simp
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simpa) (by simpa)
      rfl
    ·
      apply SEq_Cast.of.SEq.Eq (by simp)
      erw [ReshapeCast.eq.Reshape.of.Prod.Eq (by simp) (by simp)]
      apply SEqReshape.of.Eq
      simp
      omega

private lemma ndarray_eq_case
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : sₜ.length > s'ₜ.length)
  (h_eq : sₜ.length = s'ₜ.length + 1)
  (X : NDArray α (n :: (sₐ :: sₜ ++ [k])))
  (Y : NDArray α (s'ₐ :: s'ₜ ++ [n', k']))
  (i : Fin n) :
-- imply
  (X.einsum Y)[i]'(GtLengthDot.of.GeLengthS.ndarray (by grind) X Y i) ≃ X[i].einsum Y := by
-- proof
  simp [GetElem.getElem]
  have h_batch : (n :: sₐ :: sₜ).length > (s'ₐ :: s'ₜ).length := by
    simp only [List.length_cons]
    have h_tail : sₜ.length ≥ s'ₜ.length := by omega
    omega
  have h_min_length : sₜ.length ⊓ (sₜ.length + 1 + 1) = sₜ.length := by omega
  have := Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2.ndarray (by simp) (by simp) X Y
  erw [Get.of.Eq.GtLength_0.ndarray (by simp [List.matmul_shape]) this ⟨i, by rw [← Length.eq.Get_0.of.GtLength_0.ndarray (by simp [List.matmul_shape])]; exact GtLengthDot.of.GeLengthS.ndarray (by grind) X Y i⟩]
  conv_rhs => erw [Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2.ndarray (by simp) (by simp)]
  simp
  apply SEq_Cast.of.SEq.Eq (by simp [List.matmul_shape, List.broadcast_shape])
  rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray (i := ⟨i, by simp [List.broadcast_shape]; split_ifs <;> simp_all⟩) (by simp) (by simp [List.broadcast_shape, List.matmul_shape])]
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape, List.matmul_shape])
  simp
  have h_s : sₜ.length = s'ₜ.length + 1 := h_eq
  erw [GetTensordot.eq.Cast_MatmulGet.of.GtLengthS.fin.ndarray (by simp; grind) _ _ ⟨i, by simp⟩]
  apply SEqCast.of.SEq.Eq
  ·
    simp [List.broadcast_shape]
    split_ifs with h h h h h h h h
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      omega
    ·
      simp [h_min_length]
      rw [TailAppend.eq.AppendTail.of.GtLength_0 (by simp; omega)]
      rw [Append_Append.eq.AppendAppend]
      repeat rw [TakeCons.eq.Cons_Take.of.Gt_0 (by grind)]
      simp
      repeat rw [TakeAppend.eq.Take.of.GeLength (by grind)]
      conv_rhs =>
        rw [TakeCons.eq.Cons_Take.of.Gt_0 (by grind)]
        rw [DropCons.eq.Drop_Sub_1.of.Gt_0 (by grind)]
      rw [ZipWith__Append.eq.AppendZipWithS]
      simp
      congr 1
    ·
      omega
  ·
    rw [Tensordot.eq.Matmul.of.Length.ndarray (by simp [h_s]; omega)]
    apply SEqMatmulS.of.SEq.SEq.Eq.Eq.ndarray (by simp) (by rfl) (by simp; grind)
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray (i := ⟨i, by grind⟩) (by simp) (by simp)]
    apply SEqCast.of.SEq.Eq (by simp)
    simp
    rw [GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin.ndarray (by simp) (by grind) (d := ⟨((n :: sₐ :: (sₜ ++ [k])).take ((sₜ ++ [k]).length + 1 + 1 - 2)).length + 1, by grind⟩)]
    simp
    apply SEqCast.of.SEq.Eq (by simp)
    apply SEqResizeS.of.SEq.Val.Eq.ndarray (by simp) (by simp)
    have h_cons := Cons_Append_List.eq.AppendTake_Length sₜ sₐ k k
    erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin.ndarray (i := ⟨i, by grind⟩) (by grind) (by simpa)]
    ·
      simp
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simpa) (by simpa)
      rfl
    ·
      apply SEq_Cast.of.SEq.Eq (by simp)
      erw [ReshapeCast.eq.Reshape.of.Prod.Eq.ndarray (by simp) (by simp)]
      apply SEqReshape.of.Eq.ndarray
      simp
      omega

/--
attribute generated:
- [path](?lemma=Tensor.GetEinsum.as.EinsumGet.of.GtLengthS)
- [fin](?lemma=Tensor.GetEinsum.as.EinsumGet.of.GtLengthS.fin)
-/
@[path, fin]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : sₜ.length > s'ₜ.length)
  (X : Tensor α (n :: (sₐ :: sₜ ++ [k])))
  (Y : Tensor α (s'ₐ :: s'ₜ ++ [n', k']))
  (i : Fin n) :
-- imply
  (X.einsum Y)[i]'(GtLengthDot.of.GeLengthS (by grind) X Y i) ≃ X[i].einsum Y := by
-- proof
  if h_gt : sₜ.length > s'ₜ.length + 1 then
    exact gt_case h_s h_gt X Y i
  else
    exact eq_case h_s (by omega) X Y i

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : sₜ.length > s'ₜ.length)
  (X : NDArray α (n :: (sₐ :: sₜ ++ [k])))
  (Y : NDArray α (s'ₐ :: s'ₜ ++ [n', k']))
  (i : Fin n) :
-- imply
  (X.einsum Y)[i]'(GtLengthDot.of.GeLengthS.ndarray (by grind) X Y i) ≃ X[i].einsum Y := by
-- proof
  if h_gt : sₜ.length > s'ₜ.length + 1 then
    exact ndarray_gt_case h_s h_gt X Y i
  else
    exact ndarray_eq_case h_s (by omega) X Y i


-- created on 2026-07-16
-- updated on 2026-12-26
