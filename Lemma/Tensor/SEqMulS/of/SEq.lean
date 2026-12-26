import Lemma.Bool.SEq.is.Eq
import Lemma.Tensor.Mul.of.Eq
import Def.Data.Tensor.Defs
import Def.Logic.SEq
import Notation.Logic.HEqual
import Instance.HEqual.Tensor.Tensor
open Bool Tensor


@[path]
private lemma main
  [Mul α]
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B)
  (a : α) :
-- imply
  A * a ≃ B * a := by
-- proof
  have h_n := h.left
  subst h_n
  apply SEq.of.Eq
  apply Mul.of.Eq
  apply Eq.of.SEq h

@[path]
private lemma ndarray
  [Mul α]
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : A ＝ B)
  (a : α) :
-- imply
  (A * a) ＝ (B * a) := by
-- proof
  change SEq _ _ at h ⊢
  have h_n := h.left
  subst h_n
  apply SEq.of.Eq
  apply Mul.of.Eq.ndarray
  apply Eq.of.SEq h


-- created on 2025-12-01
-- updated on 2026-12-14
