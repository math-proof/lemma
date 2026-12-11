import Lemma.Bool.SEqUFnS.of.SEq
import Notation.Data.Tensor.Permute
open Bool


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B) :
-- imply
  Aᵀ ≃ Bᵀ := by
-- proof
  apply SEqUFnS.of.SEq h

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : SEq (Vector := fun shape => NDArray α shape) A B) :
-- imply
  SEq (Vector := fun shape => NDArray α shape) A.T B.T := by
-- proof
  apply SEqUFnS.of.SEq h


-- created on 2026-07-12
-- updated on 2026-12-11
