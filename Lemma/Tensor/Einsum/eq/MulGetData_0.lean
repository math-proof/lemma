import Instance.LinearAlgebra.Matrix.Matmul


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (X : Tensor α [])
  (Y : Tensor α s) :
-- imply
  X.einsum Y = X.data[0] * Y := by
-- proof
  unfold Tensor.einsum
  split_ifs
  repeat grind

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α [])
  (Y : NDArray α s) :
-- imply
  X.einsum Y = X.data ⟨0, by simp⟩ * Y := by
-- proof
  unfold NDArray.einsum
  split_ifs
  repeat grind


-- created on 2026-01-06
-- updated on 2026-12-13
