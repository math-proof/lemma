import Lemma.Tensor.MatmulBFn.eq.BFnMatmul.of.Length.All_EqBFn0.All_EqSumMap.All_EqMapS
import Lemma.Tensor.MulDiv.eq.DivMul
import Lemma.Tensor.SumDiv.eq.DivSum
open Tensor


@[path]
private lemma main
  [Semifield α]
  {s s' : List ℕ}
-- given
  (h_len : s.length = s'.length)
  (A : Tensor α (s ++ [m, t]))
  (C : Tensor α (s' ++ [t, k]))
  (B : Tensor α []) :
-- imply
  (A / B).matmul C h_len = A.matmul C h_len / B :=
-- proof
  MatmulBFn.eq.BFnMatmul.of.Length.All_EqBFn0.All_EqSumMap.All_EqMapS MulDiv.eq.DivMul SumDiv.eq.DivSum (zero_div ·) h_len A C B

@[path]
private lemma ndarray
  [Semifield α]
  {s s' : List ℕ}
-- given
  (h_len : s.length = s'.length)
  (A : NDArray α (s ++ [m, t]))
  (C : NDArray α (s' ++ [t, k]))
  (B : NDArray α []) :
-- imply
  (A / B).matmul C h_len = A.matmul C h_len / B :=
-- proof
  MatmulBFn.eq.BFnMatmul.of.Length.All_EqBFn0.All_EqSumMap.All_EqMapS.ndarray MulDiv.eq.DivMul.ndarray SumDiv.eq.DivSum.ndarray (zero_div ·) h_len A C B


-- created on 2026-08-15
-- updated on 2026-12-28
