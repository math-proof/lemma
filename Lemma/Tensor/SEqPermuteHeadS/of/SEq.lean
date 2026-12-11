import Lemma.Bool.SEqUFnS.of.SEq
import Def.Data.Tensor.Permute
import Instance.HEqual.NDArray.NDArray
import Notation.Logic.HEqual
open Bool


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B)
  (i : ℕ) :
-- imply
  A.permuteHead i ≃ B.permuteHead i := by
-- proof
  apply SEqUFnS.of.SEq h

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : A ＝ B)
  (i : ℕ) :
-- imply
  (A.permuteHead i) ＝ (B.permuteHead i) := by
-- proof
  change SEq _ _ at h ⊢
  apply SEqUFnS.of.SEq h


-- created on 2025-10-26
-- updated on 2026-12-11
