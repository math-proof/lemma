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
  (h_i : i = i') :
-- imply
  A.rotate i ≃ B.rotate i' := by
-- proof
  subst h_i
  apply SEqUFnS.of.SEq h

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : A ＝ B)
  (h_i : i = i') :
-- imply
  (A.rotate i) ＝ (B.rotate i') := by
-- proof
  change SEq _ _ at h ⊢
  subst h_i
  apply SEqUFnS.of.SEq h


-- created on 2025-10-19
-- updated on 2026-12-11
