import Lemma.Tensor.DotBFn.eq.BFnDot.of.GeLength_2.GeLength_2.All_EqBFn0.All_EqSumMap.All_EqMapS
import Lemma.Tensor.MulDiv.eq.DivMul
import Lemma.Tensor.SumDiv.eq.DivSum
open Tensor


@[path]
private lemma main
  [Semifield α]
-- given
  (hs : s.length ≥ 2)
  (hs' : s'.length ≥ 2)
  (A : Tensor α s)
  (C : Tensor α s')
  (B : Tensor α []) :
-- imply
  (A / B) ⬝ᵥ C = A ⬝ᵥ C / B :=
-- proof
  DotBFn.eq.BFnDot.of.GeLength_2.GeLength_2.All_EqBFn0.All_EqSumMap.All_EqMapS
    MulDiv.eq.DivMul SumDiv.eq.DivSum (fun b => zero_div b) hs hs' A C B

@[path]
private lemma ndarray
  [Semifield α]
-- given
  (h_s : s.length ≥ 2)
  (h_s' : s'.length ≥ 2)
  (A : NDArray α s)
  (C : NDArray α s')
  (B : NDArray α []) :
-- imply
  (A / B) ⬝ᵥ C = A ⬝ᵥ C / B :=
-- proof
  DotBFn.eq.BFnDot.of.GeLength_2.GeLength_2.All_EqBFn0.All_EqSumMap.All_EqMapS.ndarray
    MulDiv.eq.DivMul.ndarray SumDiv.eq.DivSum.ndarray (fun b => zero_div b) h_s h_s' A C B


-- created on 2026-08-13
-- updated on 2026-12-27
