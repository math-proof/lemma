import Lemma.Tensor.MatmulBFn.eq.BFnMatmul.of.Length.All_EqBFn0.All_EqSumMap.All_EqMapS
import Lemma.Tensor.MulMul
import Lemma.Tensor.SumMul.eq.MulSum
open Tensor


@[path]
private lemma main
  [CommSemiring α]
  {s s' : List ℕ}
-- given
  (h_len : s.length = s'.length)
  (A : Tensor α (s ++ [m, t]))
  (C : Tensor α (s' ++ [t, k]))
  (B : Tensor α []) :
-- imply
  (A * B).matmul C h_len = A.matmul C h_len * B :=
-- proof
  MatmulBFn.eq.BFnMatmul.of.Length.All_EqBFn0.All_EqSumMap.All_EqMapS (f := (· * · : α → α → α)) MulMul SumMul.eq.MulSum (zero_mul ·) h_len A C B

@[path]
private lemma ndarray
  [CommSemiring α]
  {s s' : List ℕ}
-- given
  (h_len : s.length = s'.length)
  (A : NDArray α (s ++ [m, t]))
  (C : NDArray α (s' ++ [t, k]))
  (B : NDArray α []) :
-- imply
  (A * B).matmul C h_len = A.matmul C h_len * B :=
-- proof
  MatmulBFn.eq.BFnMatmul.of.Length.All_EqBFn0.All_EqSumMap.All_EqMapS.ndarray (f := (· * · : α → α → α)) MulMul.ndarray SumMul.eq.MulSum.ndarray (zero_mul ·) h_len A C B


-- created on 2026-08-15
-- updated on 2026-12-28
