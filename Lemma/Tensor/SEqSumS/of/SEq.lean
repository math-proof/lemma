import Lemma.Bool.SEqUFnS.of.SEq
import Def.Data.Tensor.Sum
import Instance.HEqual.NDArray.NDArray
import Notation.Logic.HEqual
open Bool


@[path]
private lemma main
  [Add α] [Zero α]
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B)
  (i : ℕ) :
-- imply
  A.sum i ≃ B.sum i := by
-- proof
  apply SEqUFnS.of.SEq h

@[path]
private lemma ndarray
  [Add α] [Zero α]
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : A ＝ B)
  (i : ℕ) :
-- imply
  (A.sum i) ＝ (B.sum i) := by
-- proof
  change SEq _ _ at h ⊢
  apply SEqUFnS.of.SEq h


-- created on 2025-06-29
-- updated on 2026-12-11
