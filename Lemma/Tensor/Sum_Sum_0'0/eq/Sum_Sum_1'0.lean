import Lemma.Tensor.Sum_Sum_0'0.as.Sum_Sum_1'0
import Def.Data.Tensor.Defs.Part3
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat
open Bool Tensor


@[path, comm]
private lemma main
  [AddCommMonoid α]
-- given
  (X : Tensor α [m, n]) :
-- imply
  (X.sum 0).sum 0 = (X.sum 1).sum 0 := by
-- proof
  apply Eq.of.SEq
  apply Sum_Sum_0'0.as.Sum_Sum_1'0 (by grind)


-- created on 2026-07-23
