import Lemma.Tensor.EqSumUnsqueeze
import Lemma.Tensor.Stack.eq.Unsqueeze
import Def.FunctionFin_Tensor.Tensor_Cons
open Tensor


@[path]
private lemma main
  [AddZeroClass α]
-- given
  (X : Tensor α s) :
-- imply
  ∑ _ < 1, X = X := by
-- proof
  rw [Stack.eq.Unsqueeze]
  apply EqSumUnsqueeze

@[path]
private lemma ndarray
  [AddZeroClass α]
-- given
  (X : NDArray α s) :
-- imply
  ([_ : 1] X).sum 0 = X := by
-- proof
  rw [Stack.eq.Unsqueeze.ndarray]
  apply EqSumUnsqueeze.ndarray

@[path]
private lemma fn
  [AddZeroClass α]
-- given
  (X : Fin 1 → Tensor α s) :
-- imply
  ∑ i < 1, X i = X 0 := by
-- proof
  rw [← main (X 0)]
  congr 1

@[path]
private lemma ndarray_fn
  [AddZeroClass α]
-- given
  (X : Fin 1 → NDArray α s) :
-- imply
  ([i : 1] X[i]).sum 0 = X[0] := by
-- proof
  rw [← ndarray X[0]]
  congr 1
  congr 1
  funext i
  fin_cases i
  rfl


-- created on 2026-07-22
-- updated on 2026-12-21
