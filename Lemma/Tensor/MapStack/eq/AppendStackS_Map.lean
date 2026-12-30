import Lemma.Tensor.MapStack.eq.Stack_Map
import Lemma.Tensor.Stack.eq.AppendStackS
import Def.FunctionFin_Tensor.Tensor_Cons
open Tensor


@[path]
private lemma main
  {n : ℕ}
  {f : α → β}
-- given
  (X : ℕ → Tensor α s) :
-- imply
  ([i < n + j] X i).map f = Tensor.vstack ([i < n] ((X i).map f)) ([i < j] ((X (n + i)).map f)) := by
-- proof
  have h := MapStack.eq.Stack_Map (f := f) (X := fun i : Fin (n + j) => X ↑i)
  simp only [GetElem.getElem] at h
  rw [h]
  rw [Stack.eq.AppendStackS (fun i => (X i).map f)]

@[path]
private lemma ndarray
  {n : ℕ}
  {f : α → β}
-- given
  (X : ℕ → NDArray α s) :
-- imply
  ([i : n + j] X i).map f = NDArray.vstack ([i : n] ((X i).map f)) ([i : j] ((X (n + i)).map f)) := by
-- proof
  have h := MapStack.eq.Stack_Map.ndarray (f := f) (X := fun i : Fin (n + j) => X ↑i)
  simp only [GetElem.getElem] at h
  rw [h]
  rw [Stack.eq.AppendStackS.ndarray (fun i => (X i).map f)]


-- created on 2026-08-19
-- updated on 2026-12-24
