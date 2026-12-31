import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat


@[path]
private lemma main
  [Add α] [Zero α]
  {A B : Tensor α s}
-- given
  (h : A = B)
  (i : ℕ) :
-- imply
  A.sum i = B.sum i := by
-- proof
  subst h
  simp

@[path]
private lemma ndarray
  [Add α] [Zero α]
  {A B : NDArray α s}
-- given
  (h : A = B)
  (i : ℕ) :
-- imply
  A.sum i = B.sum i := by
-- proof
  subst h
  simp


-- created on 2020-08-26
-- updated on 2026-12-11
