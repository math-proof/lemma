import Lemma.Bool.SEqUFnS.of.SEq
import Def.Data.Tensor.Unsqueeze
open Bool


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B)
  (d : ℕ) :
-- imply
  A.unsqueeze d ≃ B.unsqueeze d := by
-- proof
  apply SEqUFnS.of.SEq h

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : SEq (Vector := fun shape => NDArray α shape) A B)
  (d : ℕ) :
-- imply
  SEq (Vector := fun shape => NDArray α shape)
    (A.unsqueeze d) (B.unsqueeze d) := by
-- proof
  apply SEqUFnS.of.SEq h


-- created on 2025-07-13
-- updated on 2026-12-11
