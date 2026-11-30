import Instance.LinearAlgebra.Matrix.Matmul
import Instance.Data.Vector.Basic.Dot


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
  {t : Tensor α [n]}
  {X Y : Tensor α [n, n]}
-- given
  (h : X = Y) :
-- imply
  t ⬝ᵥ X = t ⬝ᵥ Y :=
-- proof
  congrArg (fun M : Tensor α [n, n] => t ⬝ᵥ M) h

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {t : NDArray α [n]}
  {X Y : NDArray α [n, n]}
-- given
  (h : X = Y) :
-- imply
  t ⬝ᵥ X = t ⬝ᵥ Y :=
-- proof
  congrArg (fun M : NDArray α [n, n] => t ⬝ᵥ M) h


-- created on 2020-08-16
-- updated on 2026-11-30
