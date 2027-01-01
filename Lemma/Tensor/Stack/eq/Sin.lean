import Def.Tensor.Tensor.Function
import Class.Analysis.SpecialFunctions.Trigonometric
import Lemma.Tensor.Eq_Stack
import Lemma.Tensor.MapStack.eq.Stack_Map
import Def.Tensor.Tensor
open Tensor


@[path]
private lemma main
  [Sin α]
-- given
  (X : Tensor α (n :: s)) :
-- imply
  [i < n] X[i].sin = X.sin := by
-- proof
  conv_rhs => rw [Eq_Stack X]
  exact (Stack_Map.eq.MapStack (fun i : Fin n => X[i]))

@[path]
private lemma ndarray
  [Sin α]
-- given
  (X : NDArray α (n :: s)) :
-- imply
  [i : n] X[i].sin = X.sin := by
-- proof
  conv_rhs => rw [Eq_Stack.ndarray X]
  exact (Stack_Map.eq.MapStack.ndarray (fun i : Fin n => X[i]))


-- created on 2023-06-08
-- updated on 2026-12-21
