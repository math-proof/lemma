import Lemma.Bool.SEqUFnS.of.SEq
import Instance.Data.Tensor.Exp
open Bool Exp


@[path]
private lemma main
  [Exp α]
  {X : Tensor α s}
  {Y : Tensor α s'}
-- given
  (h : X ≃ Y) :
-- imply
  exp X ≃ exp Y := by
-- proof
  apply SEqUFnS.of.SEq h

@[path]
private lemma ndarray
  [Exp α]
  {X : NDArray α s}
  {Y : NDArray α s'}
-- given
  (h : SEq (Vector := fun shape => NDArray α shape) X Y) :
-- imply
  SEq (Vector := fun shape => NDArray α shape) (exp X) (exp Y) := by
-- proof
  apply SEqUFnS.of.SEq h


-- created on 2025-12-04
-- updated on 2026-12-11
