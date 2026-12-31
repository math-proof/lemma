import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Type.Type
import Def.Tensor.Tensor


@[path]
private lemma main
  {k n l : ℤ}
-- given
  (h₀ : k ≤ n) :
-- imply
  relu (k - min l n) = relu (k - l) := by
-- proof
  unfold relu
  if hln : l ≤ n then
    simp [min_eq_left hln]
  else
    have hnl : n ≤ l := le_of_not_ge hln
    have hk : k - n ≤ 0 := sub_nonpos.mpr h₀
    have hkl : k - l ≤ 0 := by
      linarith
    simp [min_eq_right hnl, max_eq_right hk, max_eq_right hkl]


-- created on 2021-12-25
-- updated on 2026-10-26
