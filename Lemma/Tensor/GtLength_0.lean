import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Lemma.Tensor.GtLength_0.of.GtLength_0
open Tensor Nat


@[path]
private lemma main
  {X : Tensor α s}
-- given
  (i : Fin X.length) :
-- imply
  s.length > 0 := by
-- proof
  apply GtLength_0.of.GtLength_0
  apply Gt_0 i

@[path]
private lemma ndarray
  {X : NDArray α s}
-- given
  (i : Fin X.length) :
-- imply
  s.length > 0 := by
-- proof
  cases s with
  | nil => exact i.elim0
  | cons _ _ => simp


-- created on 2025-10-06
-- updated on 2026-12-08
