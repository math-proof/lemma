import Lean
import Instance.Data.Tensor.Tensor
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.Stack.Unexpander
import Def.Tensor.Unexpander
import Lemma.Vector.EqGetRange
import Lemma.Vector.GetMap.eq.UFnGet
import Def.FunctionFin_Tensor.Tensor_Cons
open Vector


@[path]
private lemma main
  {g : List ℕ → List ℕ}
-- given
  (f : Tensor α s → Tensor α (g s))
  (X : Tensor α (n :: s)) :
-- imply
  Tensor.OfVector (X.toVector.map f) = [i < n] (f X[i]) := by
-- proof
  unfold Stack
  congr
  ext i
  erw [GetMap.eq.UFnGet.fin]
  erw [GetMap.eq.UFnGet.fin]
  erw [EqGetRange.fin]
  simp [GetElem.getElem]
  simp [Tensor.get]
  simp [GetElem.getElem]
  rfl

@[path]
private lemma ndarray
  {g : List ℕ → List ℕ}
-- given
  (f : NDArray α s → NDArray α (g s))
  (X : NDArray α (n :: s)) :
-- imply
  NDArray.OfVector (fun i : Fin n => f X[i]) = [i : n] f X[i] := by
-- proof
  rfl


-- created on 2025-07-13
-- updated on 2026-12-11
