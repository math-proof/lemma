import Def.Tensor_Append.Tensor_AppendBroadcastShape.Tensor_Append
open Bool Nat Tensor


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (X : Tensor α [m, n])
  (Y : Tensor α [n, k]) :
-- imply
  let X : Tensor α ([] ++ [m, n]) := X
  X.tensordot Y (s' := []) = X.bmm Y := by
-- proof
  unfold Tensor.tensordot
  simp
  unfold Tensor.matmul
  rfl

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α [m, n])
  (Y : NDArray α [n, k]) :
-- imply
  let X : NDArray α ([] ++ [m, n]) := X
  X.tensordot Y (s' := []) = X.bmm Y := by
-- proof
  unfold NDArray.tensordot
  simp
  unfold NDArray.matmul
  rfl


-- created on 2026-07-15
-- updated on 2026-12-25
