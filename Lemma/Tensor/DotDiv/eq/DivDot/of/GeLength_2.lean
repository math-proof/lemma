import Lemma.Tensor.DotBFn.eq.BFnDot.of.GeLength_2.All_EqBFn0.All_EqSumMap.All_EqMapS
import Lemma.Tensor.MulDiv.eq.DivMul
import Lemma.Tensor.SumDiv.eq.DivSum
open Tensor


@[path]
private lemma main
  [Semifield α]
-- given
  (hs' : s'.length ≥ 2)
  (A : Tensor α [n])
  (C : Tensor α s')
  (B : Tensor α []) :
-- imply
  (A / B) ⬝ᵥ C = A ⬝ᵥ C / B :=
-- proof
  DotBFn.eq.BFnDot.of.GeLength_2.All_EqBFn0.All_EqSumMap.All_EqMapS MulDiv.eq.DivMul SumDiv.eq.DivSum (zero_div ·) hs' A C B

@[path]
private lemma ndarray
  [Semifield α]
-- given
  (h_s' : s'.length ≥ 2)
  (A : NDArray α [n])
  (C : NDArray α s')
  (B : NDArray α []) :
-- imply
  (A / B) ⬝ᵥ C = A ⬝ᵥ C / B :=
-- proof
  DotBFn.eq.BFnDot.of.GeLength_2.All_EqBFn0.All_EqSumMap.All_EqMapS.ndarray
    MulDiv.eq.DivMul.ndarray SumDiv.eq.DivSum.ndarray (zero_div ·) h_s' A C B

@[path]
private lemma left
  [Semifield α]
-- given
  (hs : s.length ≥ 2)
  (A : Tensor α s)
  (C : Tensor α [n'])
  (B : Tensor α []) :
-- imply
  (A / B) ⬝ᵥ C = A ⬝ᵥ C / B :=
-- proof
  DotBFn.eq.BFnDot.of.GeLength_2.All_EqBFn0.All_EqSumMap.All_EqMapS.left MulDiv.eq.DivMul SumDiv.eq.DivSum (zero_div ·) hs A C B

@[path]
private lemma ndarray_left
  [Semifield α]
-- given
  (h_s : s.length ≥ 2)
  (A : NDArray α s)
  (C : NDArray α [n'])
  (B : NDArray α []) :
-- imply
  (A / B) ⬝ᵥ C = A ⬝ᵥ C / B :=
-- proof
  DotBFn.eq.BFnDot.of.GeLength_2.All_EqBFn0.All_EqSumMap.All_EqMapS.ndarray_left
    MulDiv.eq.DivMul.ndarray SumDiv.eq.DivSum.ndarray (zero_div ·) h_s A C B


-- created on 2026-08-13
-- updated on 2026-12-27
