import Def.Tensor_Append.Tensor_AppendBroadcastShape.Tensor_Append


@[path]
private lemma main
  [Mul α] [Zero α] [Add α]
  {A : Tensor α (s ++ [m, n])}
  {B : Tensor α (s' ++ [n, k])}
-- given
  (h_A : A = A')
  (h_B : B = B') :
-- imply
  A.tensordot B = A'.tensordot B' := by
-- proof
  rw [h_A, h_B]

@[path]
private lemma ndarray
  [Mul α] [Zero α] [Add α]
  {A : NDArray α (s ++ [m, n])}
  {B : NDArray α (s' ++ [n, k])}
-- given
  (h_A : A = A')
  (h_B : B = B') :
-- imply
  A.tensordot B = A'.tensordot B' := by
-- proof
  rw [h_A, h_B]


-- created on 2026-01-13
-- updated on 2026-12-11
