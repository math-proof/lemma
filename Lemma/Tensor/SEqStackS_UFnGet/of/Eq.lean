import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.Eq
import Lemma.Tensor.EqGetStack
open Tensor Bool


@[path]
private lemma main
  {g : List ℕ → List ℕ}
-- given
  (h : n = m)
  (f : Tensor α s → Tensor α (g s))
  (X : Tensor α (n :: s)) :
-- imply
  have : X.length = m := by aesop
  [i < n] (f X[i]) ≃ [i < m] (f X[i]) := by
-- proof
  apply SEq.of.All_SEqGetS.Eq.Eq h rfl
  simp_all
  intro i
  simp [GetElem.getElem]
  erw [EqGetStack.fin (f := fun k : Fin n => f (X.get k))]
  conv_rhs => erw [EqGetStack.fin (f := fun k : Fin m => f (X.get ⟨k.val, h.symm ▸ k.isLt⟩))]
  rfl

@[path]
private lemma ndarray
  {g : List ℕ → List ℕ}
-- given
  (h : n = m)
  (f : NDArray α s → NDArray α (g s))
  (X : NDArray α (n :: s)) :
-- imply
  have : X.length = m := by aesop
  [i : n] (f X[i]) ＝ [i : m] (f X[i]) := by
-- proof
  subst h
  exact SEq.rfl _


-- created on 2025-07-13
-- updated on 2026-12-19
