import Lemma.Bool.SEq.is.Eq
import Lemma.Vector.CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
import Def.Tensor.Nat
import Def.Logic.SEq
import Instance.HEqual.Tensor.Tensor
import Notation.Logic.HEqual
open Bool Vector


@[path]
private lemma main
  {A : Tensor α (n :: s)}
  {B : Tensor α (n' :: s)}
-- given
  (h : A ≃ B) :
-- imply
  A.toVector ≃ B.toVector := by
-- proof
  unfold Tensor.toVector
  have h_n := h.left
  simp at h_n
  apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp)
  simp
  subst h_n
  have h := Eq.of.SEq h
  subst h
  rfl

@[path]
private lemma ndarray
  {A : NDArray α (n :: s)}
  {B : NDArray α (n' :: s)}
-- given
  (h : A ＝ B) :
-- imply
  SEq (Vector := fun k => Fin k → NDArray α s) A.toVector B.toVector := by
-- proof
  change SEq _ _ at h
  have h_n := h.left
  simp at h_n
  subst h_n
  have h := Eq.of.SEq h
  subst h
  rfl


-- created on 2026-01-11
-- updated on 2026-12-11
