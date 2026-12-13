import Lemma.Tensor.SEqRepeatS.of.SEq.Val.Eq
open Tensor


@[path]
private lemma main
  {X : Tensor α s}
  {X' : Tensor α s'}
-- given
  (h : X ≃ X')
  (n : ℕ)
  (d : Fin s.length):
-- imply
  have h_s := h.left.symm
  X.repeat d n ≃ X'.repeat ⟨d, by simp [h_s]⟩ n :=
-- proof
  SEqRepeatS.of.SEq.Val.Eq rfl (by simp) h

@[path]
private lemma ndarray
  {X : NDArray α s}
  {X' : NDArray α s'}
-- given
  (h : X ＝ X')
  (n : ℕ)
  (d : Fin s.length):
-- imply
  have h_s := h.left.symm
  (X.repeat d n) ＝ (X'.repeat ⟨d, by simp [h_s]⟩ n) :=
-- proof
  SEqRepeatS.of.SEq.Val.Eq.ndarray rfl (by simp) h


-- created on 2025-11-18
-- updated on 2026-12-14
