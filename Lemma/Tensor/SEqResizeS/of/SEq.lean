import Lemma.Tensor.SEqResizeS.of.SEq.Val.Eq
open Tensor


@[path]
private lemma main
  [Zero α]
  {X : Tensor α s}
  {X' : Tensor α s'}
-- given
  (h : X ≃ X')
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  have h_s := h.left.symm
  X.resize d n ≃ X'.resize ⟨d, by simp [h_s]⟩ n :=
-- proof
  SEqResizeS.of.SEq.Val.Eq rfl (by simp) h

@[path]
private lemma ndarray
  [Zero α]
  {X : NDArray α s}
  {X' : NDArray α s'}
-- given
  (h : X ＝ X')
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  have h_s := h.left.symm
  (X.resize d n) ＝ (X'.resize ⟨d, by simp [h_s]⟩ n) :=
-- proof
  SEqResizeS.of.SEq.Val.Eq.ndarray rfl (by simp) h


-- created on 2026-07-10
-- updated on 2026-12-14
