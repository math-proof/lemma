import Lemma.Tensor.Matmul.as.Bmm.of.Eq
import Lemma.Tensor.Einsum.as.Tensordot.of.Get_SubLength.GeLength_2.GeLength_2
import Lemma.Tensor.SEqMulS.of.SEq.SEq
import Lemma.Tensor.SEqRepeatS.of.SEq.Val.Eq
import Lemma.Tensor.SEqSumS.of.SEq.Eq
import Lemma.Tensor.SEqTS.of.SEq
import Lemma.Tensor.SEqUnsqueezeS.of.SEq.Eq
import Instance.LinearAlgebra.Matrix.Matmul
open Bool List Tensor Vector


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α (bz ++ [m, k]))
  (B : Tensor α (bz ++ [k, n])) :
-- imply
  let A' : Tensor α (bz ++ [m, 1, k]) := cast (congrArg (Tensor α) (by simp [InsertIdxAppend.eq.Append_InsertIdx])) (A.unsqueeze (bz.length + 1))
  let A' : Tensor α (bz ++ [m, n, k]) := cast (congrArg (Tensor α) (by simp)) (A'.repeat ⟨bz.length + 1, by grind⟩ n)
  let B' : Tensor α (bz ++ [n, k]) := cast (congrArg (Tensor α) (by simp_all [SwapAppend.eq.Append_Swap.of.LeLength.LeLength])) Bᵀ
  let B' : Tensor α (bz ++ [1, n, k]) := cast (congrArg (Tensor α) (by simp [InsertIdxAppend.eq.Append_Cons])) (B'.unsqueeze bz.length)
  let B' : Tensor α (bz ++ [m, n, k]) := cast (congrArg (Tensor α) (by simp)) (B'.repeat ⟨bz.length, by grind⟩ m)
  A ⬝ᵥ B ≃ (A' * B').sum (bz.length + 2) := by
-- proof
  simp [Dot.dot]
  rw [Einsum.eq.Cast_Tensordot.of.Get_SubLength.GeLength_2.GeLength_2 (by grind) (by grind) (by grind)]
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape, List.matmul_shape])
  simp [tensordot]
  rw [Matmul.eq.Cast_Bmm.of.Eq (by simp)]
  simp
  unfold bmm
  simp
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape, EraseIdxAppend.eq.Append_EraseIdx])
  apply SEqSumS.of.SEq.Eq (by simp)
  apply SEqMulS.of.SEq.SEq
  ·
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq
    ·
      simp
    ·
      simp
    ·
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
      repeat simp [InsertIdxAppend.eq.Append_InsertIdx]
      apply SEqUnsqueezeS.of.SEq.Eq _ (by grind)
      apply SEqCast.of.SEq.Eq (by simp)
      rfl
  ·
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq
    ·
      simp
    ·
      simp
    ·
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
      repeat simp [InsertIdxAppend.eq.Append_Cons]
      apply SEqUnsqueezeS.of.SEq.Eq _ (by grind)
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
      repeat rw [SwapAppend.eq.Append_Swap.of.LeLength.LeLength (by grind) (by grind)]; simp
      apply SEqTS.of.SEq
      apply SEqCast.of.Eq
      simp

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α (bz ++ [m, k]))
  (B : NDArray α (bz ++ [k, n])) :
-- imply
  let A' : NDArray α (bz ++ [m, 1, k]) :=
    cast (congrArg (NDArray α)
      (by simp [InsertIdxAppend.eq.Append_InsertIdx]))
      (A.unsqueeze (bz.length + 1))
  let A' : NDArray α (bz ++ [m, n, k]) :=
    cast (congrArg (NDArray α) (by simp))
      (A'.repeat ⟨bz.length + 1, by grind⟩ n)
  let B' : NDArray α (bz ++ [n, k]) :=
    cast (congrArg (NDArray α)
      (by simp_all [SwapAppend.eq.Append_Swap.of.LeLength.LeLength])) B.T
  let B' : NDArray α (bz ++ [1, n, k]) :=
    cast (congrArg (NDArray α) (by simp [InsertIdxAppend.eq.Append_Cons]))
      (B'.unsqueeze bz.length)
  let B' : NDArray α (bz ++ [m, n, k]) :=
    cast (congrArg (NDArray α) (by simp))
      (B'.repeat ⟨bz.length, by grind⟩ m)
  A ⬝ᵥ B ≃ (A' * B').sum (bz.length + 2) := by
-- proof
  simp [Dot.dot]
  rw [Einsum.eq.Cast_Tensordot.of.Get_SubLength.GeLength_2.GeLength_2.ndarray
    (by grind) (by grind) (by grind)]
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape, List.matmul_shape])
  simp [NDArray.tensordot]
  rw [Matmul.eq.Cast_Bmm.of.Eq.ndarray (by simp)]
  simp
  unfold NDArray.bmm
  simp
  apply SEqCast.of.SEq.Eq
    (by simp [List.broadcast_shape, EraseIdxAppend.eq.Append_EraseIdx])
  apply SEqSumS.of.SEq.Eq.ndarray (by simp)
  apply SEq.of.SEqDataS.Eq.ndarray (by simp)
  apply SEqMulS.of.SEq.SEq.ndarray
  ·
    apply SEqDataS.of.SEq.ndarray
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq.ndarray
    ·
      simp
    ·
      simp
    ·
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
      repeat simp [InsertIdxAppend.eq.Append_InsertIdx]
      apply SEqUnsqueezeS.of.SEq.Eq.ndarray _ (by grind)
      apply SEqCast.of.SEq.Eq (by simp)
      rfl
  ·
    apply SEqDataS.of.SEq.ndarray
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq.ndarray
    ·
      simp
    ·
      simp
    ·
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
      repeat simp [InsertIdxAppend.eq.Append_Cons]
      apply SEqUnsqueezeS.of.SEq.Eq.ndarray _ (by grind)
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
      repeat rw [SwapAppend.eq.Append_Swap.of.LeLength.LeLength
        (by grind) (by grind)]; simp
      apply SEqTS.of.SEq.ndarray
      apply SEqCast.of.Eq
      simp


-- created on 2026-07-10
-- updated on 2026-12-25
