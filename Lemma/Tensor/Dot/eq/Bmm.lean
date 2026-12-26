import Lemma.Tensor.Einsum.eq.Bmm
import Instance.LinearAlgebra.Matrix.Matmul
open Tensor


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A : Tensor α [m, k])
  (B : Tensor α [k, n]) :
-- imply
  A ⬝ᵥ B = A.bmm B := by
-- proof
  simp [Dot.dot]
  rw [Einsum.eq.Bmm]
  rfl

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (A : NDArray α [m, k])
  (B : NDArray α [k, n]) :
-- imply
  A ⬝ᵥ B = A.bmm B := by
-- proof
  simp [Dot.dot]
  rw [Einsum.eq.Bmm.ndarray]
  rfl


-- created on 2026-07-21
-- updated on 2026-12-25
