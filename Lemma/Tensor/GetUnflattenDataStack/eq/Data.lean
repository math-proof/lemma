import Lean
import Instance.Data.Tensor.Tensor
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.Stack.Unexpander
import Def.Tensor.Unexpander
import Lemma.Vector.GetMap.eq.UFnGet
import Lemma.Vector.EqUnflattenFlatten
import Def.FunctionFin_Tensor.Tensor_Cons
open Vector


@[path]
private lemma fin
-- given
  (f : Fin n → Tensor α s)
  (i : Fin n) :
-- imply
  ([i < n] f[i]).data.unflatten[i] = f[i].data := by
-- proof
  unfold Stack Tensor.OfVector
  erw [← Eq_UnflattenFlatten]
  simp [GetElem.getElem]
  erw [GetMap.eq.UFnGet.fin]
  congr
  simp [List.Vector.get]
  simp [List.Vector.range]

@[path]
private lemma ndarray_fin
-- given
  (f : Fin n → NDArray α s)
  (i : Fin n) :
-- imply
  ([i : n] f[i]).data.unflatten[i] = f[i].data :=
-- proof
  congrFun (EqUnflattenFlatten.fun (f.map NDArray.data)) i

@[path]
private lemma main
-- given
  (f : ℕ → Tensor α s)
  (i : Fin n) :
-- imply
  ([i < n] f i).data.unflatten[i] = (f i).data :=
-- proof
  fin (fun k : Fin n => f k) i

@[path]
private lemma ndarray
-- given
  (f : ℕ → NDArray α s)
  (i : Fin n) :
-- imply
  ([i : n] f i).data.unflatten[i] = (f i).data :=
-- proof
  ndarray_fin (fun k : Fin n => f k) i


-- created on 2025-07-17
-- updated on 2026-12-28
