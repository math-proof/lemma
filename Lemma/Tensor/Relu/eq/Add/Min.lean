import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Type.Type
import Def.Tensor.Tensor
import Mathlib.Basic.Real.Basic


@[path]
private lemma main
  {x y : ℝ} :
-- imply
  relu (y - x) = y - min x y := by
-- proof
  unfold relu
  obtain h | h := le_total x y
  ·
    rw [min_eq_left h, max_eq_left (by linarith)]
  ·
    rw [min_eq_right h, max_eq_right (by linarith)]
    ring


-- created on 2021-12-15
