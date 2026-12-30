import Def.Tensor_Append.Tensor_AppendBroadcastShape.Tensor_Append
open Bool List


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h : s.length = s'.length)
  (X : Tensor α (s ++ [m, n]))
  (Y : Tensor α (s' ++ [n, k])) :
-- imply
  X.tensordot Y = X.matmul Y (by grind) := by
-- proof
  unfold Tensor.tensordot
  simp [h]

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h : s.length = s'.length)
  (X : NDArray α (s ++ [m, n]))
  (Y : NDArray α (s' ++ [n, k])) :
-- imply
  X.tensordot Y = X.matmul Y (by grind) := by
-- proof
  unfold NDArray.tensordot
  simp [h]


-- created on 2026-01-12
-- updated on 2026-12-11
