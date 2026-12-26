import Notation.Logic.SEq
import Structure.Data.Tensor.Defs
import Def.Data.Tensor.Defs
import Def.Logic.SEq
import Instance.HEqual.Tensor.Tensor
import Notation.Logic.HEqual


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B) :
-- imply
  A.data ≃ B.data := by
-- proof
  simp [SEq] at h ⊢
  aesop

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : A ＝ B) :
-- imply
  Function.SEq A.data B.data := by
-- proof
  change SEq _ _ at h
  simp [SEq, Function.SEq] at h ⊢
  aesop


-- created on 2025-05-29
-- updated on 2026-12-11
