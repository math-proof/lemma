import Lemma.Tensor.DotBFn.eq.BFnDot.of.GeLength_2.All_EqBFn0.All_EqSumMap.All_EqMapS
import Lemma.Tensor.MulMul
import Lemma.Tensor.SumMul.eq.MulSum
open Tensor


@[path]
private lemma main
  [CommSemiring α]
-- given
  (hs' : s'.length ≥ 2)
  (A : Tensor α [n])
  (C : Tensor α s')
  (B : Tensor α []) :
-- imply
  (A * B) ⬝ᵥ C = A ⬝ᵥ C * B :=
-- proof
  DotBFn.eq.BFnDot.of.GeLength_2.All_EqBFn0.All_EqSumMap.All_EqMapS (f := (· * · : α → α → α))
    MulMul SumMul.eq.MulSum (zero_mul ·) hs' A C B

@[path]
private lemma ndarray
  [CommSemiring α]
-- given
  (h_s' : s'.length ≥ 2)
  (A : NDArray α [n])
  (C : NDArray α s')
  (B : NDArray α []) :
-- imply
  (A * B) ⬝ᵥ C = A ⬝ᵥ C * B :=
-- proof
  DotBFn.eq.BFnDot.of.GeLength_2.All_EqBFn0.All_EqSumMap.All_EqMapS.ndarray (f := (· * · : α → α → α))
    MulMul.ndarray SumMul.eq.MulSum.ndarray (zero_mul ·) h_s' A C B

@[path]
private lemma left
  [CommSemiring α]
-- given
  (hs : s.length ≥ 2)
  (A : Tensor α s)
  (C : Tensor α [n'])
  (B : Tensor α []) :
-- imply
  (A * B) ⬝ᵥ C = A ⬝ᵥ C * B :=
-- proof
  DotBFn.eq.BFnDot.of.GeLength_2.All_EqBFn0.All_EqSumMap.All_EqMapS.left (f := (· * · : α → α → α))
    MulMul SumMul.eq.MulSum (zero_mul ·) hs A C B

@[path]
private lemma ndarray_left
  [CommSemiring α]
-- given
  (h_s : s.length ≥ 2)
  (A : NDArray α s)
  (C : NDArray α [n'])
  (B : NDArray α []) :
-- imply
  (A * B) ⬝ᵥ C = A ⬝ᵥ C * B :=
-- proof
  DotBFn.eq.BFnDot.of.GeLength_2.All_EqBFn0.All_EqSumMap.All_EqMapS.ndarray_left (f := (· * · : α → α → α))
    MulMul.ndarray SumMul.eq.MulSum.ndarray (zero_mul ·) h_s A C B


-- created on 2026-08-15
-- updated on 2026-12-27
