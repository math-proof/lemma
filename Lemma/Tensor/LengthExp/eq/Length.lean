import Theorem.Data.Tensor.Functions
open Exp


@[path]
private lemma main
  [Exp α]
-- given
  (X : Tensor α s) :
-- imply
  (exp X).length = X.length := by
-- proof
  cases s <;>
  .
    simp [Tensor.length]

@[path]
private lemma ndarray
  [Exp α]
-- given
  (X : NDArray α s) :
-- imply
  (exp X).length = X.length := by
-- proof
  cases s <;>
  .
    simp [NDArray.length]


-- created on 2025-10-08
-- updated on 2026-12-10
