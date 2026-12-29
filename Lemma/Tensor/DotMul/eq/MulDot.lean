import Lemma.Tensor.MapDot.eq.DotMap.of.All_Eq_Map.All_EqMulMap.All_EqBFn0.All_EqSumMap.All_EqMapS
import Lemma.Tensor.MulMul
import Lemma.Tensor.SumMul.eq.MulSum
open Tensor


@[path]
private lemma main
  [CommSemiring α]
-- given
  (A : Tensor α s)
  (B : Tensor α [])
  (C : Tensor α s') :
-- imply
  (A * B) ⬝ᵥ C = A ⬝ᵥ C * B :=
-- proof
  DotMap.eq.MapDot.of.All_Eq_Map.All_EqMulMap.All_EqBFn0.All_EqSumMap.All_EqMapS (f := (· * · : α → α → α))
    MulMul SumMul.eq.MulSum (zero_mul ·) MulMul.comm_right MulMul.comm_left A B C

@[path]
private lemma ndarray
  [CommSemiring α]
-- given
  (A : NDArray α s)
  (B : NDArray α [])
  (C : NDArray α s') :
-- imply
  (A * B) ⬝ᵥ C = A ⬝ᵥ C * B :=
-- proof
  DotMap.eq.MapDot.of.All_Eq_Map.All_EqMulMap.All_EqBFn0.All_EqSumMap.All_EqMapS.ndarray (f := (· * · : α → α → α))
    MulMul.ndarray SumMul.eq.MulSum.ndarray (zero_mul ·) MulMul.ndarray_comm_right MulMul.ndarray_comm_left A B C


-- created on 2026-08-15
-- updated on 2026-12-29
