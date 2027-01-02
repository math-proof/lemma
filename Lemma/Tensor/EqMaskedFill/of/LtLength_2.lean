import Def.ListNat.SimeqSize_FinProd
import Lean
import Instance.Data.Tensor.Tensor
import Def.Stack.Unexpander
import Def.Tensor.Unexpander
import Lemma.List.EqCons_Tail.NeLength_0
import Def.Tensor.Tensor.FunctionIntFunction_Bool.Int
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat


@[path]
private lemma main
  [Zero α]
-- given
  (h : s.length < 2)
  (X : Tensor α s)
  (d : ℤ)
  (cmp : ℤ → ℤ → Bool) :
-- imply
  X.masked_fill d cmp = X := by
-- proof
  unfold Tensor.masked_fill
  rw [dite_eq_right (by omega), dite_eq_left h]

@[path]
private lemma ndarray
  [Zero α]
-- given
  (h : s.length < 2)
  (X : NDArray α s)
  (d : ℤ)
  (cmp : ℤ → ℤ → Bool) :
-- imply
  X.masked_fill d cmp = X := by
-- proof
  unfold NDArray.masked_fill
  simp [h]


-- created on 2026-07-29
-- updated on 2026-11-30
