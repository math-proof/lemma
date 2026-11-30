import Instance.LinearAlgebra.Matrix.Matmul
import Instance.Data.Vector.Basic.Dot


@[path]
private lemma left
  [Mul α] [Add α] [Zero α]
  {X Y : Tensor α s}
  {lhs : Tensor α s'}
-- given
  (h : X = Y) :
-- imply
  lhs ⬝ᵥ X = lhs ⬝ᵥ Y := by
-- proof
  rw [h]

@[path]
private lemma ndarray_left
  [Mul α] [Add α] [Zero α]
  {X Y : NDArray α s}
  {lhs : NDArray α s'}
-- given
  (h : X = Y) :
-- imply
  lhs ⬝ᵥ X = lhs ⬝ᵥ Y := by
-- proof
  rw [h]

@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
  {X Y : Tensor α s}
  {rhs : Tensor α s'}
-- given
  (h : X = Y) :
-- imply
  X ⬝ᵥ rhs = Y ⬝ᵥ rhs := by
-- proof
  rw [h]

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {X Y : NDArray α s}
  {rhs : NDArray α s'}
-- given
  (h : X = Y) :
-- imply
  X ⬝ᵥ rhs = Y ⬝ᵥ rhs := by
-- proof
  rw [h]


-- created on 2021-10-04
-- updated on 2026-11-30
