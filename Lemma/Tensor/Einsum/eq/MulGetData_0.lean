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
  have h := main ⟨List.Vector.ofFn X.data⟩ ⟨List.Vector.ofFn Y.data⟩
  apply congrArg NDArray.mk
  funext i
  rw [h]
  simp only [HMul.hMul]
  erw [List.Vector.get_map]
  erw [List.Vector.get_ofFn]
  change (List.Vector.ofFn X.data).get ⟨0, by simp⟩ * Y.data i = X.data ⟨0, by simp⟩ * Y.data i
  rw [List.Vector.get_ofFn]


-- created on 2026-01-06
-- updated on 2026-11-30
