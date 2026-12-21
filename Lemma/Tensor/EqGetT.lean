import Lemma.Tensor.PermuteCast.as.Permute.of.Eq
import Lemma.Tensor.GetCast.as.Get.of.Eq.GtLength_0
import Lemma.Tensor.Get.of.Eq
import Lemma.Tensor.SEqPermute
import Lemma.Tensor.Get.of.Data.as.FlattenTransposeSplitAt_1
import Lemma.Tensor.PermuteTail.eq.CastRotate.of.LeLength
open Tensor Vector List Bool
set_option maxHeartbeats 900000


private lemma main_rot
  {X : Tensor α [m, n]}
  {i : Fin m}
  {j : Fin n}
-- given
  (h_x : (i : ℕ) < X.length)
  (h_y : (j : ℕ) < (X.get ⟨(i : ℕ), h_x⟩).length)
  (h_swap : [n, m] = [m, n].permute 1 (-1))
  (h_i2 : (i : ℕ) < ((cast (congrArg (Tensor α) h_swap.symm) (X.rotate 1)).get j).length) :
-- imply
  ((cast (congrArg (Tensor α) h_swap.symm) (X.rotate 1)).get j).get ⟨(i : ℕ), h_i2⟩ =
    (X.get ⟨(i : ℕ), h_x⟩).get ⟨(j : ℕ), h_y⟩ := by
-- proof
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin
    (s' := [m, n].permute 1 (-1))
    (by simp)
    (by simpa)
    (X.rotate 1)
    ⟨j, by grind⟩
  simp at this
  erw [this]
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin
    (s' := ([m, n].permute 1 (-1)).tail)
    (by simp)
    (by simp; grind)
    ((X.rotate 1).get j)
    ⟨i, by grind⟩
  simp at this
  conv_lhs => erw [this]
  apply EqCast.of.SEq
  apply SEq.of.Eq
  unfold Tensor.rotate
  simp
  have h_cast := congrArg (List.Vector α) (MulProdS.eq.ProdAppend ([m, n].drop (1 % [m, n].length)) ([m, n].take (1 % [m, n].length)))
  let data := cast h_cast (X.data.splitAt 1).transpose.flatten
  have h_data : data = cast h_cast (X.data.splitAt 1).transpose.flatten := rfl
  erw [← h_data]
  let X' : Tensor α [n, m] := ⟨data⟩
  have h_X' : X' = ⟨data⟩ := rfl
  erw [← h_X']
  apply Get.of.Data.as.FlattenTransposeSplitAt_1
  simp [X']
  apply Eq.of.Eq_Cast.Eq (by simp) h_data

private lemma ndarray_main_rot
  {X : NDArray α [m, n]}
  {i : Fin m}
  {j : Fin n}
-- given
  (h_x : (i : ℕ) < X.length)
  (h_y : (j : ℕ) < (X.get ⟨(i : ℕ), h_x⟩).length)
  (h_swap : [n, m] = [m, n].permute 1 (-1))
  (h_i2 : (i : ℕ) < ((cast (congrArg (NDArray α) h_swap.symm) (X.rotate 1)).get j).length) :
-- imply
  ((cast (congrArg (NDArray α) h_swap.symm) (X.rotate 1)).get j).get ⟨(i : ℕ), h_i2⟩ =
    (X.get ⟨(i : ℕ), h_x⟩).get ⟨(j : ℕ), h_y⟩ := by
-- proof
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right
    (s' := [m, n].permute 1 (-1))
    (by simp)
    (by simpa)
    (X.rotate 1)
    ⟨j, by grind⟩
  simp at this
  simp only [GetElem.getElem] at this
  erw [this]
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right
    (s' := ([m, n].permute 1 (-1)).tail)
    (by simp)
    (by simp; grind)
    ((X.rotate 1).get j)
    ⟨i, by grind⟩
  simp at this
  simp only [GetElem.getElem] at this
  conv_lhs => erw [this]
  apply EqCast.of.SEq
  apply SEq.of.Eq
  unfold NDArray.rotate
  simp
  have h_cast := congrArg (fun k => Fin k → α)
    (MulProdS.eq.ProdAppend ([m, n].drop (1 % [m, n].length)) ([m, n].take (1 % [m, n].length)))
  let data := cast h_cast (Function.flatten (Function.transpose (Function.splitAt X.data 1)))
  have h_data : data = cast h_cast (Function.flatten (Function.transpose (Function.splitAt X.data 1))) := rfl
  erw [← h_data]
  let X' : NDArray α [n, m] := ⟨data⟩
  have h_X' : X' = ⟨data⟩ := rfl
  erw [← h_X']
  apply Get.of.Data.as.FlattenTransposeSplitAt_1.ndarray
  simp [X']
  exact Vector.Eq.of.Eq_Cast.Eq.fun (by simp) h_data

private lemma main_seq
  {X : Tensor α [m, n]}
  {i : Fin m}
  {j : Fin n}
-- given
  (h_j : (j : ℕ) < (X.permute 1 (-1)).length)
  (h_i : (i : ℕ) < ((X.permute 1 (-1)).get ⟨(j : ℕ), h_j⟩).length)
  (h_x : (i : ℕ) < X.length)
  (h_y : (j : ℕ) < (X.get ⟨(i : ℕ), h_x⟩).length)
  (h_swap : [n, m] = [m, n].permute 1 (-1)) :
-- imply
  ((X.permute 1 (-1)).get ⟨(j : ℕ), h_j⟩).get ⟨(i : ℕ), h_i⟩ ≃
    (X.get ⟨(i : ℕ), h_x⟩).get ⟨(j : ℕ), h_y⟩ := by
-- proof
  apply SEq.of.Eq
  unfold Tensor.permute
  simp
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin
    (s' := [m, n].permute 1 (-1))
    (by simp)
    (by simpa)
    (X.permuteTail 2)
    ⟨j, by grind⟩
  simp at this
  erw [this]
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin
    (s' := ([m, n].permute 1 (-1)).tail)
    (by simp)
    (by simp; grind)
    ((X.permuteTail 2).get j)
    ⟨i, by grind⟩
  simp at this
  erw [this]
  apply EqCast.of.SEq
  apply SEq.of.Eq
  have := PermuteTail.eq.CastRotate.of.LeLength (n := 2) (X := X) (by simp)
  simp at this
  rw [this]
  apply main_rot (X := X) (i := i) (j := j) h_x h_y h_swap

private lemma ndarray_main_seq
  {X : NDArray α [m, n]}
  {i : Fin m}
  {j : Fin n}
-- given
  (h_j : (j : ℕ) < (X.permute 1 (-1)).length)
  (h_i : (i : ℕ) < ((X.permute 1 (-1)).get ⟨(j : ℕ), h_j⟩).length)
  (h_x : (i : ℕ) < X.length)
  (h_y : (j : ℕ) < (X.get ⟨(i : ℕ), h_x⟩).length)
  (h_swap : [n, m] = [m, n].permute 1 (-1)) :
-- imply
  ((X.permute 1 (-1)).get ⟨(j : ℕ), h_j⟩).get ⟨(i : ℕ), h_i⟩ ≃
    (X.get ⟨(i : ℕ), h_x⟩).get ⟨(j : ℕ), h_y⟩ := by
-- proof
  apply SEq.of.Eq
  unfold NDArray.permute
  simp
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right
    (s' := [m, n].permute 1 (-1))
    (by simp)
    (by simpa)
    (X.permuteTail 2)
    ⟨j, by grind⟩
  simp at this
  simp only [GetElem.getElem] at this
  erw [this]
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right
    (s' := ([m, n].permute 1 (-1)).tail)
    (by simp)
    (by simp; grind)
    ((X.permuteTail 2).get j)
    ⟨i, by grind⟩
  simp at this
  simp only [GetElem.getElem] at this
  erw [this]
  apply EqCast.of.SEq
  apply SEq.of.Eq
  have := PermuteTail.eq.CastRotate.of.LeLength.ndarray (n := 2) (X := X) (by simp)
  simp at this
  rw [this]
  apply ndarray_main_rot (X := X) (i := i) (j := j) h_x h_y h_swap

/--
attribute generated:
- [path](?lemma=Tensor.EqGetT)
- [fin](?lemma=Tensor.EqGetT.fin)
- [comm](?lemma=Tensor.Eq_GetT)
- [fin.comm](?lemma=Tensor.Eq_GetT.fin)
-/
@[path, fin, comm, fin.comm]
private lemma main
-- given
  (X : Tensor α [m, n])
  (i : Fin m)
  (j : Fin n) :
-- imply
  Xᵀ[j, i] = X[i, j] := by
-- proof
  unfold Tensor.T
  simp
  unfold Tensor.transpose
  simp [Permute.eq.Cast]
  simp [GetElem.getElem]
  have := PermuteCast.eq.Cast_Permute.of.Eq (s' := [m, n].permute 0 0) (by rw [List.EqPermute]) X ⟨1, by grind⟩ (-1)
  simp at this
  have := Tensor.Get.of.Eq.fin this (i := ⟨j, by simp [List.EqPermute]⟩)
  erw [this]
  have h_s : [m, n] = [m, n].permute 0 0 := by rw [List.EqPermute]
  have h_s : [m, n].permute ⟨1, by grind⟩ (-1) = ([m, n].permute 0 0).permute ⟨1, by grind⟩ (-1) := by
    grind
  let X' := cast (congrArg (Tensor α) h_s) (X.permute ⟨1, by grind⟩ (-1))
  have h_swap : ([m, n].permute 0 0).permute ⟨1, by grind⟩ (-1) = [m, n].swap 0 1 := by
    simp [Swap.eq.PermutePermute.of.Lt.GtLength]
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin
    (s' := [m, n].swap 0 1)
    (by simp)
    h_swap
    X'
    ⟨j, by simp⟩
  simp [X'] at this
  erw [this]
  let X' := (cast (congrArg (Tensor α) h_s) (X.permute 1 (-1))).get j
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin
    (s' := ([m, n].swap 0 1).tail)
    (by simp)
    (by grind)
    X'
    ⟨i, by simp⟩
  simp [X'] at this
  erw [this]
  apply EqCast.of.SEq
  simp at h_swap
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin
    (s' := ([m, n].permute 0 0).permute ⟨1, by grind⟩ (-1))
    (by simp)
    (by congr 1)
    (X.permute 1 (-1))
    ⟨j, by grind⟩
  simp at this
  erw [this]
  let X' := (X.permute 1 (-1)).get ⟨j, by grind⟩
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin
    (s' := (([m, n].permute 0 0).permute ⟨1, by grind⟩ (-1)).tail)
    (by simp)
    (by grind)
    X'
    ⟨i, by simp [h_swap]⟩
  simp [X'] at this
  erw [this]
  apply SEqCast.of.SEq.Eq (by grind)
  refine main_seq (X := X) (i := i) (j := j) ?_ ?_ ?_ ?_ ?_
  exact (h_s.trans h_swap).symm

@[path, comm]
private lemma ndarray
-- given
  (X : NDArray α [m, n])
  (i : Fin m)
  (j : Fin n) :
-- imply
  X.T[j, i] = X[i, j] := by
-- proof
  unfold NDArray.T
  simp
  unfold NDArray.transpose
  simp [Permute.eq.Cast.ndarray]
  simp [GetElem.getElem]
  have := PermuteCast.eq.Cast_Permute.of.Eq.ndarray (s' := [m, n].permute 0 0) (by rw [List.EqPermute]) X ⟨1, by grind⟩ (-1)
  simp at this
  have := Tensor.Get.of.Eq.ndarray this (i := ⟨j, by simp [List.EqPermute]⟩)
  simp only [GetElem.getElem] at this
  erw [this]
  have h_s : [m, n] = [m, n].permute 0 0 := by rw [List.EqPermute]
  have h_s : [m, n].permute ⟨1, by grind⟩ (-1) = ([m, n].permute 0 0).permute ⟨1, by grind⟩ (-1) := by
    grind
  let X' := cast (congrArg (NDArray α) h_s) (X.permute ⟨1, by grind⟩ (-1))
  have h_swap : ([m, n].permute 0 0).permute ⟨1, by grind⟩ (-1) = [m, n].swap 0 1 := by
    simp [Swap.eq.PermutePermute.of.Lt.GtLength]
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right
    (s' := [m, n].swap 0 1)
    (by simp)
    h_swap
    X'
    ⟨j, by simp⟩
  simp [X'] at this
  simp only [GetElem.getElem] at this
  erw [this]
  let X' := (cast (congrArg (NDArray α) h_s) (X.permute 1 (-1))).get j
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right
    (s' := ([m, n].swap 0 1).tail)
    (by simp)
    (by grind)
    X'
    ⟨i, by simp⟩
  simp [X'] at this
  simp only [GetElem.getElem] at this
  erw [this]
  apply EqCast.of.SEq
  simp at h_swap
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right
    (s' := ([m, n].permute 0 0).permute ⟨1, by grind⟩ (-1))
    (by simp)
    (by congr 1)
    (X.permute 1 (-1))
    ⟨j, by grind⟩
  simp at this
  simp only [GetElem.getElem] at this
  erw [this]
  let X' := (X.permute 1 (-1)).get ⟨j, by grind⟩
  have := GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right
    (s' := (([m, n].permute 0 0).permute ⟨1, by grind⟩ (-1)).tail)
    (by simp)
    (by grind)
    X'
    ⟨i, by simp [h_swap]⟩
  simp [X'] at this
  simp only [GetElem.getElem] at this
  erw [this]
  apply SEqCast.of.SEq.Eq (by grind)
  refine ndarray_main_seq (X := X) (i := i) (j := j) ?_ ?_ ?_ ?_ ?_
  exact (h_s.trans h_swap).symm


-- created on 2025-07-13
-- updated on 2026-12-21
