import Lemma.Bool.SEqUFnS.of.SEq
import Def.Data.Tensor.Permute
open Bool


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B)
  (i : ℕ) :
-- imply
  A.permuteTail i ≃ B.permuteTail i := by
-- proof
  apply SEqUFnS.of.SEq h

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : SEq (Vector := fun shape => NDArray α shape) A B)
  (i : ℕ) :
-- imply
  SEq (Vector := fun shape => NDArray α shape) (A.permuteTail i) (B.permuteTail i) := by
-- proof
  apply SEqUFnS.of.SEq h


-- created on 2025-10-26
-- updated on 2026-12-11
