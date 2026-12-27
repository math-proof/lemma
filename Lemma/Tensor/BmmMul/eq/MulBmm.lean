import Lemma.Tensor.BmmBFn.eq.BFnBmm
import Lemma.Tensor.MulMul
import Lemma.Tensor.SumMul.eq.MulSum
open Tensor


@[path]
private lemma main
  [CommSemiring α]
-- given
  (A : Tensor α (bz ++ [m, k]))
  (C : Tensor α (bz ++ [k, n]))
  (B : Tensor α []) :
-- imply
  (A * B).bmm C = A.bmm C * B :=
-- proof
  BmmBFn.eq.BFnBmm (f := (· * · : α → α → α))
    MulMul
    SumMul.eq.MulSum
    A C B

@[path]
private lemma ndarray
  [CommSemiring α]
-- given
  (A : NDArray α (bz ++ [m, k]))
  (C : NDArray α (bz ++ [k, n]))
  (B : NDArray α []) :
-- imply
  (A * B).bmm C = A.bmm C * B :=
-- proof
  BmmBFn.eq.BFnBmm.ndarray (f := (· * · : α → α → α))
    MulMul.ndarray
    SumMul.eq.MulSum.ndarray
    A C B


-- created on 2026-08-15
-- updated on 2026-12-27
