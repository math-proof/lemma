import Instance.Data.Tensor.Tensor
import Lemma.Vector.EqDiv_0'0
open Tensor Vector Rat


@[path]
private lemma main
  [GroupWithZero α]
-- given
  (X : Tensor α s) :
-- imply
  X / 0 = 0 := by
-- proof
  apply Eq.of.EqDataS
  rw [EqData0'0]
  simp [HDiv.hDiv]
  simp [Div.div]
  rw [EqData0'0]
  apply EqDiv_0'0 X.data

@[path]
private lemma ndarray
  [GroupWithZero α]
-- given
  (X : NDArray α s) :
-- imply
  X / 0 = 0 := by
-- proof
  apply ndarray_data_injective
  funext i
  exact div_zero (X.data i)


-- created on 2025-11-30
-- updated on 2026-12-15
