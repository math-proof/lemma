import Lemma.Tensor.Dot.eq.Bmm
import Lemma.Tensor.SEqMulS.of.SEq.SEq
import Lemma.Tensor.SEqRepeatS.of.SEq.Val.Eq
import Lemma.Tensor.SEqSumS.of.SEq.Eq
import Lemma.Tensor.SEqTS.of.SEq
import Lemma.Tensor.SEqUnsqueezeS.of.SEq.Eq
import Def.Tensor.Tensor_Set.Nat.FinLength
open Bool Tensor Vector


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [m, k])
  (B : Tensor α [k, n]) :
-- imply
  let A' : Tensor α [m, 1, k] := A.unsqueeze 1
  let A' : Tensor α [m, n, k] := cast (congrArg (Tensor α) (by simp)) (A'.repeat ⟨1, by grind⟩ n)
  let B' : Tensor α [n, k] := Bᵀ
  let B' : Tensor α [1, n, k] := B'.unsqueeze 0
  let B' : Tensor α [m, n, k] := cast (congrArg (Tensor α) (by simp)) (B'.repeat ⟨0, by grind⟩ m)
  A ⬝ᵥ B = (A' * B').sum 2 := by
-- proof
  rw [Dot.eq.Bmm]
  simp [Tensor.bmm]
  congr 1

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [m, k])
  (B : NDArray α [k, n]) :
-- imply
  let A' : NDArray α [m, 1, k] := A.unsqueeze 1
  let A' : NDArray α [m, n, k] := cast (congrArg (NDArray α) (by simp)) (A'.repeat ⟨1, by grind⟩ n)
  let B' : NDArray α [n, k] := B.T
  let B' : NDArray α [1, n, k] := B'.unsqueeze 0
  let B' : NDArray α [m, n, k] := cast (congrArg (NDArray α) (by simp)) (B'.repeat ⟨0, by grind⟩ m)
  A ⬝ᵥ B = (A' * B').sum 2 := by
-- proof
  rw [Dot.eq.Bmm.ndarray]
  simp [NDArray.bmm]
  congr 1

@[path]
private lemma resize
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [m, k])
  (B : Tensor α [k', n]) :
-- imply
  let k := k ⊔ k'
  let A' : Tensor α [m, k] := A.resize ⟨1, by grind⟩ k
  let A' : Tensor α [m, 1, k] := A'.unsqueeze 1
  let A' : Tensor α [m, n, k] := cast (congrArg (Tensor α) (by simp)) (A'.repeat ⟨1, by grind⟩ n)
  let B' : Tensor α [k, n] := B.resize ⟨0, by grind⟩ k
  let B' : Tensor α [n, k] := B'ᵀ
  let B' : Tensor α [1, n, k] := B'.unsqueeze 0
  let B' : Tensor α [m, n, k] := cast (congrArg (Tensor α) (by simp)) (B'.repeat ⟨0, by grind⟩ m)
  A ⬝ᵥ B = (A' * B').sum 2 := by
-- proof
  simp [Dot.dot]
  unfold einsum
  simp
  apply EqCast.of.SEq.Eq (by simp [List.broadcast_shape, List.matmul_shape])
  unfold tensordot
  simp
  unfold matmul bmm
  simp
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqSumS.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqMulS.of.SEq.SEq
  ·
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq (by simp) (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqResizeS.of.SEq.Val.Eq (by grind) (by grind)
    rfl
  ·
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq (by simp) (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq _ (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqTS.of.SEq
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqResizeS.of.SEq.Val.Eq (by grind) (by grind)
    rfl

@[path]
private lemma ndarray_resize
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [m, k])
  (B : NDArray α [k', n]) :
-- imply
  let k := k ⊔ k'
  let A' : NDArray α [m, k] := A.resize ⟨1, by grind⟩ k
  let A' : NDArray α [m, 1, k] := A'.unsqueeze 1
  let A' : NDArray α [m, n, k] := cast (congrArg (NDArray α) (by simp)) (A'.repeat ⟨1, by grind⟩ n)
  let B' : NDArray α [k, n] := B.resize ⟨0, by grind⟩ k
  let B' : NDArray α [n, k] := B'.T
  let B' : NDArray α [1, n, k] := B'.unsqueeze 0
  let B' : NDArray α [m, n, k] := cast (congrArg (NDArray α) (by simp)) (B'.repeat ⟨0, by grind⟩ m)
  A ⬝ᵥ B = (A' * B').sum 2 := by
-- proof
  simp [Dot.dot]
  simp [NDArray.einsum]
  apply EqCast.of.SEq.Eq (by simp [List.broadcast_shape, List.matmul_shape])
  simp [NDArray.tensordot]
  simp [NDArray.matmul, NDArray.bmm]
  apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
  apply SEqSumS.of.SEq.Eq.ndarray (by simp [List.broadcast_shape])
  apply SEq.of.SEqDataS.Eq.ndarray (by simp [List.broadcast_shape])
  apply SEqMulS.of.SEq.SEq.ndarray
  ·
    apply SEqDataS.of.SEq.ndarray
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq.ndarray (by simp) (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq.ndarray _ (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqResizeS.of.SEq.Val.Eq.ndarray (by grind) (by grind)
    apply SEq.rfl
  ·
    apply SEqDataS.of.SEq.ndarray
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    apply SEqRepeatS.of.SEq.Val.Eq.ndarray (by simp) (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqUnsqueezeS.of.SEq.Eq.ndarray _ (by simp [List.broadcast_shape])
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqTS.of.SEq.ndarray
    apply SEqCast.of.SEq.Eq (by simp [List.broadcast_shape])
    apply SEqResizeS.of.SEq.Val.Eq.ndarray (by grind) (by grind)
    apply SEq.rfl


-- created on 2026-07-10
-- updated on 2026-12-26
