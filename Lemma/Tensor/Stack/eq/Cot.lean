import Def.Data.Tensor.Cot
import Lemma.Tensor.Eq_Stack
import Lemma.Tensor.MapStack.eq.Stack_Map
open Tensor


@[path]
private lemma main
  [Cot α]
-- given
  (X : Tensor α (n :: s)) :
-- imply
  [i < n] X[i].cot = X.cot := by
-- proof
  conv_rhs => rw [Eq_Stack X]
  exact (Stack_Map.eq.MapStack (fun i : Fin n => X[i]))

@[path]
private lemma ndarray
  [Cot α]
-- given
  (X : NDArray α (n :: s)) :
-- imply
  [i : n] X[i].cot = X.cot := by
-- proof
  conv_rhs => rw [Eq_Stack.ndarray X]
  exact (Stack_Map.eq.MapStack.ndarray (fun i : Fin n => X[i]))


-- created on 2023-06-08
-- updated on 2026-12-21
