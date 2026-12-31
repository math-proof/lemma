import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Instance.Data.Tensor.Tensor
import Lemma.Vector.EqFlattenUnflatten
import Lemma.Nat.Eq_0.of.Le_0
import Lemma.Fin.EqCastCongrArgFin.Eq
import Lemma.Vector.ArraySlice.as.GetSplitAt_1.of.GtGet_0.GtLength_0.Eq_ProdTail
import Lemma.Vector.GetCast_Map.eq.UFnGet.of.Eq.Lt
import Lemma.Bool.EqCast.of.SEq
import Def.FunctionFin_Tensor.Tensor_Cons
open Vector Bool Nat Fin


@[path]
private lemma main
-- given
  (X : Tensor α (s₀ :: s)) :
-- imply
  X.data = ((List.Vector.range s₀).map fun i => X[i].data).flatten := by
-- proof
  let data : List.Vector α (s₀ * s.prod) := X.data
  have h_data : X.data = data := rfl
  rw [h_data, Eq_FlattenUnflatten data]
  apply Eq.Eq.UFn _ List.Vector.flatten
  rw [List.Vector.unflatten]
  congr
  funext i
  simp [GetElem.getElem, Tensor.get, Tensor.toVector]
  rw [h_data]
  apply EqCast.of.SEq
  have := ArraySlice.as.GetSplitAt_1.of.GtGet_0.GtLength_0.Eq_ProdTail (s := s₀ :: s) (n := s.prod) (i := i) (by simp_all) (by simp_all) (by simp_all) data
  apply SEq.SEq.SEq this
  erw [GetCast_Map.eq.UFnGet.of.Eq.Lt.fin (by grind) (by simp)]
  simp [GetElem.getElem]
  rfl

@[path]
private lemma ndarray
-- given
  (X : NDArray α (s₀ :: s)) :
-- imply
  X.data = (NDArray.Stack s₀ fun i => X[i]).data := by
-- proof
  funext j
  simp only [NDArray.Stack, NDArray.OfVector, Function.flatten, Function.map, finProdFinEquiv, Equiv.symm, Equiv.coe_fn_mk, Fin.divNat, Fin.modNat, List.tail_cons]
  congr 1
  simp only [Fin.ext_iff]
  rw [Nat.mul_comm (j.val / s.prod) s.prod, Nat.add_comm]
  exact (Nat.mod_add_div j.val s.prod).symm


-- created on 2025-05-06
-- updated on 2026-12-28
