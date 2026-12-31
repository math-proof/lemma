import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Type.Type
import Def.Tensor.Tensor


@[path]
private lemma main
  {i l : ℤ}
-- given
  (h : i ≥ l) :
-- imply
  relu (i + 1 - l) = i + 1 - l := by
-- proof
  unfold relu
  apply max_eq_left
  linarith [h]


-- created on 2022-04-01
