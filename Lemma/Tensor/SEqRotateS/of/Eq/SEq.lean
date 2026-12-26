import Def.Tensor.Tensor_Rotate.Nat
import Lemma.Vector.SEq.SEq.SEqUFnS
import Def.Data.Tensor.Permute
import Def.Data.Tensor.Defs
import Def.Logic.SEq
import Instance.HEqual.Tensor.Tensor
import Notation.Logic.HEqual
open Bool Vector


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
  apply SEq.SEq.SEqUFnS h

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
  apply SEq.SEq.SEqUFnS h


-- created on 2025-10-19
-- updated on 2026-12-15
