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
  (i j : ℕ) :
-- imply
  A.transpose i j ≃ B.transpose i j := by
-- proof
  apply SEqUFnS.of.SEq h

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : A ＝ B)
  (i j : ℕ) :
-- imply
  (A.transpose i j) ＝ (B.transpose i j) := by
-- proof
  change SEq _ _ at h ⊢
  apply SEqUFnS.of.SEq h


-- created on 2025-07-13
-- updated on 2026-12-11
