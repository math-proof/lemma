import Lemma.Tensor.Eq_Stack
import Instance.Data.Tensor.Pow
import Lemma.Vector.FlattenPow.eq.PowFlattenS
import Lemma.Vector.PowMapSRange.eq.MapFunPow
import Lemma.Vector.MapMap.eq.Map_Comp
import Def.FunctionFin_Tensor.Tensor_Cons
open Vector Tensor


@[path]
private lemma main
  [HPow α β α]
-- given
  (X : Tensor α (n :: s))
  (Y : Tensor β (n :: s)) :
-- imply
  [i < n] (X[i] ^ Y[i]) = X ^ Y := by
-- proof
  conv_rhs =>
    rw [Eq_Stack X]
    rw [Eq_Stack Y]
  apply Eq.symm
  unfold Stack Tensor.OfVector
  simp only [HPow.hPow]
  apply Eq.of.EqDataS
  simp [GetElem.getElem]
  simp [Tensor.map₂]
  let a := (List.Vector.range n).map fun x => (X.get x).data
  let b := (List.Vector.range n).map fun x => (Y.get x).data
  repeat erw [MapMap.eq.Map_Comp]
  show a.flatten ^ b.flatten = List.Vector.flatten ((List.Vector.range n).map fun x => (X.get x).data ^ (Y.get x).data)
  rw [← FlattenPow.eq.PowFlattenS]
  congr
  apply PowMapSRange.eq.MapFunPow

@[path]
private lemma ndarray
  [HPow α β α]
-- given
  (X : NDArray α (n :: s))
  (Y : NDArray β (n :: s)) :
-- imply
  [i : n] (X[i] ^ Y[i]) = X ^ Y := by
-- proof
  apply ndarray_data_injective
  funext k
  simp only [NDArray.Stack, NDArray.OfVector, Function.flatten, Function.map, finProdFinEquiv, Equiv.symm, Equiv.coe_fn_mk, Fin.divNat, Fin.modNat, HPow.hPow]
  congr 1
  ·
    apply congrArg X.data
    apply Fin.ext
    simpa [Nat.mul_comm] using Nat.div_add_mod k.val s.prod
  ·
    apply congrArg Y.data
    apply Fin.ext
    simpa [Nat.mul_comm] using Nat.div_add_mod k.val s.prod


-- created on 2019-10-19
-- updated on 2026-12-28
