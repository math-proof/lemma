import Lemma.Bool.SEqUFnS.of.SEq
import Notation.Data.Tensor.Permute
import Instance.HEqual.NDArray.NDArray
import Notation.Logic.HEqual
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
  (h : A ＝ B) :
-- imply
  A.T ＝ B.T := by
-- proof
  change SEq _ _ at h ⊢
  apply SEqUFnS.of.SEq h


-- created on 2026-07-12
-- updated on 2026-12-11
