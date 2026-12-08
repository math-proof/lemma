import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
import Lemma.List.LengthCons.gt.Zero
open Tensor List


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h : A ≃ B)
  (i : Fin A.length) :
-- imply
  i < B.length := by
-- proof
  have h_i := i.isLt
  match s with
  | [] =>
    contradiction
  | n :: s =>
    have h_s := h.left
    have := LengthCons.gt.Zero n s
    rw [h_s] at this
    rw [Length.eq.Get_0.of.GtLength_0 this]
    simp [← h_s]
    simp [Tensor.length]
    grind

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h : A ≃ B)
  (i : Fin A.length) :
-- imply
  i < B.length := by
-- proof
  have h_s : s = s' := h.left
  cases s with
  | nil =>
    exact i.elim0
  | cons n t =>
    subst s'
    exact i.isLt


-- created on 2025-07-24
-- updated on 2026-12-08
