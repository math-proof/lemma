import Def.Tensor_Append.Tensor_AppendBroadcastShape.Tensor_Append


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
  {s : List ℕ}
-- given
  (X : Tensor α (s ++ [m, n]))
  (Y : Tensor α (s ++ [n, k])) :
-- imply
  X.tensordot Y = X.matmul Y (by grind) := by
-- proof
  unfold Tensor.tensordot
  simp

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {s : List ℕ}
-- given
  (X : NDArray α (s ++ [m, n]))
  (Y : NDArray α (s ++ [n, k])) :
-- imply
  X.tensordot Y = X.matmul Y (by grind) := by
-- proof
  unfold NDArray.tensordot
  simp


-- created on 2026-01-11
-- updated on 2026-12-11
