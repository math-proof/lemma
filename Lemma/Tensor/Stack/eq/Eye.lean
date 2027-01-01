import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.ListNat.ListNat.ListNat
import Lean
import Instance.Data.Tensor.Tensor
import Def.Stack.Unexpander
import Def.Tensor.Unexpander
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.Tensor.Tensor.Nat


@[path]
private lemma main
  [AddMonoidWithOne α] [CharZero α] :
-- imply
  [i < n] [j < n] ((i = j : Bool).toNat) = Tensor.eye (α := α) n := by
-- proof
  unfold Tensor.eye
  rfl

@[path]
private lemma ndarray
  [AddMonoidWithOne α] [CharZero α] :
-- imply
  [i : n] [j : n] (↑((i = j : Bool).toNat) : NDArray α []) = NDArray.eye (α := α) n := by
-- proof
  apply ndarray_data_injective
  funext k
  simp [NDArray.Stack, NDArray.OfVector, Function.flatten, Function.map, NDArray.eye, Nat.cast, NatCast.natCast, finProdFinEquiv, Fin.ext_iff, Fin.divNat, Fin.modNat]
  rfl


-- created on 2018-04-16
-- updated on 2026-12-28
