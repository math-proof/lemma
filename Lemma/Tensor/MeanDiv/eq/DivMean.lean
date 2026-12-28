import Lemma.Tensor.SumDiv.eq.DivSum
import Lemma.Tensor.DivDiv
open Tensor


@[path]
private lemma main
  [Semifield α]
-- given
  (X : Tensor α s)
  (n : Tensor α []) :
-- imply
  (X / n).mean = X.mean / n := by
-- proof
  simp [Tensor.mean]
  rw [SumDiv.eq.DivSum]
  repeat rw [Div.eq.Div_GetData_0]
  rw [DivDiv]

@[path]
private lemma ndarray
  [Semifield α]
-- given
  (X : NDArray α s)
  (n : NDArray α []) :
-- imply
  (X / n).mean = X.mean / n := by
-- proof
  simp [NDArray.mean]
  rw [SumDiv.eq.DivSum.ndarray]
  repeat rw [Div.eq.Div_GetData_0.ndarray]
  rw [DivDiv.ndarray]


-- created on 2025-08-29
-- updated on 2026-12-28
