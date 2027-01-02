import Lean
import Instance.Data.Tensor.Tensor
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.Stack.Unexpander
import Def.Tensor.Unexpander
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.ListNat.SimeqSize_FinProd
import Def.Tensor.Tensor_EraseIdx.Nat


@[path]
private lemma main
-- given
  (X : Tensor α s):
-- imply
  X.data.length = s.prod := by
-- proof
  rfl

@[path]
private lemma ndarray
-- given
  (X : NDArray α s) :
-- imply
  X.data.length = s.prod := by
-- proof
  rfl


-- created on 2025-06-29
-- updated on 2026-12-09
