import Lemma.Tensor.GetUnflattenDataStack.eq.Data
import Lemma.Vector.Eq.is.All_EqGetS
import Lemma.Vector.EqGetRange
import Lemma.Vector.EqUnflatten.is.Eq_Flatten
import Def.FunctionFin_Tensor.Tensor_Cons
open Tensor Vector


@[path]
private lemma fin
-- given
  (f : Fin n → Tensor α s) :
-- imply
  ([i < n] f[i]).data = ((List.Vector.range n).map fun i => f[i].data).flatten := by
-- proof
  apply Eq_Flatten.of.EqUnflatten
  apply Eq.of.All_EqGetS
  intro i
  rw [GetUnflattenDataStack.eq.Data.fin]
  simp [GetElem.getElem]
  erw [GetMap.eq.UFnGet.fin]
  congr
  simp [EqGetRange.fin i]

@[path]
private lemma ndarray_fin
-- given
  (f : Fin n → NDArray α s) :
-- imply
  (NDArray.Stack n f).data = (fun i : Fin n => f[i].data).flatten := by
-- proof
  have hflat (v : Fin (n * s.prod) → α) : Function.flatten (Function.unflatten v) = v := by
    funext k
    exact congrArg v (finProdFinEquiv.apply_symm_apply k)
  rw [← hflat (NDArray.Stack n f).data]
  congr 1
  funext i
  exact GetUnflattenDataStack.eq.Data.ndarray_fin f i

@[path]
private lemma main
-- given
  (f : ℕ → Tensor α s) :
-- imply
  ([i < n] f i).data = ((List.Vector.range n).map fun i => (f i.val).data).flatten :=
-- proof
  fin (fun i : Fin n => f i)

@[path]
private lemma ndarray
-- given
  (f : ℕ → NDArray α s) :
-- imply
  (NDArray.Stack n fun i : Fin n => f i.val).data =
    (fun i : Fin n => (f i.val).data).flatten :=
-- proof
  ndarray_fin (fun i : Fin n => f i.val)


-- created on 2025-11-14
-- updated on 2026-12-12
