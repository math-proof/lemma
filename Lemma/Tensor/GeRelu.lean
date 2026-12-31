import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Type.Type
import Def.Tensor.Tensor


@[path]
private lemma main
  {x : ℝ} :
-- imply
  relu x ≥ x := by
-- proof
  unfold relu
  exact le_max_left _ _


-- created on 2021-12-18
