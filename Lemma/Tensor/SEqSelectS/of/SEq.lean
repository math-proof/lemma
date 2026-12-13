import Lemma.Tensor.SEqSelectS.of.SEq.Val.Val
open Tensor


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
  {d : Fin s.length}
-- given
  (h : A ≃ B)
  (i : Fin s[d]) :
-- imply
  have h_s := h.left.symm
  A.select d i ≃ B.select ⟨d, by simp [h_s]⟩ ⟨i, by simp [h_s]⟩ := by
-- proof
  apply SEqSelectS.of.SEq.Val.Val _ _ h
  rfl
  rfl

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
  {d : Fin s.length}
-- given
  (h : A ＝ B)
  (i : Fin s[d]) :
-- imply
  have h_s := h.left.symm
  (A.select d i) ＝ (B.select ⟨d, by simp [h_s]⟩ ⟨i, by simp [h_s]⟩) := by
-- proof
  apply SEqSelectS.of.SEq.Val.Val.ndarray _ _ h
  rfl
  rfl


-- created on 2025-11-28
-- updated on 2026-12-14
