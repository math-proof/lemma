import Lemma.Tensor.SEqBFnSGet.of.SEq.GtLength_0
open Tensor


@[path]
private lemma main
  [Add α] [Zero α]
  {X : Tensor α s}
  {X' : Tensor α s'}
-- given
  (h : s.length > 0)
  (h_X : X ≃ X')
  (i : Fin s[0])
  (d : ℕ) :
-- imply
  have := h_X.left
  have := GtLength.of.GtLength_0 h X i
  have := GtLength.of.GtLength_0 (by grind) X' ⟨i, by grind⟩
  X[i].sum d ≃ X'[i].sum d := by
-- proof
  apply SEqBFnSGet.of.SEq.GtLength_0 h h_X i (fun s X => X.sum d)

@[path]
private lemma ndarray
  [Add α] [Zero α]
  {X : NDArray α s}
  {X' : NDArray α s'}
-- given
  (h : s.length > 0)
  (h_X : X ≃ X')
  (i : Fin s[0])
  (d : ℕ) :
-- imply
  have := h_X.left
  have := GtLength.of.GtLength_0.ndarray h X i
  have := GtLength.of.GtLength_0.ndarray (by grind) X' ⟨i, by grind⟩
  X[i].sum d ≃ X'[i].sum d := by
-- proof
  apply SEqBFnSGet.of.SEq.GtLength_0.ndarray h h_X i (fun s X => X.sum d)


-- created on 2025-07-13
-- updated on 2026-12-21
