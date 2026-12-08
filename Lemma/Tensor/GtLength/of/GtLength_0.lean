import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
open Tensor


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h : s.length > 0)
  (X : Tensor α s)
  (i : Fin s[0]) :
-- imply
  i < X.length := by
-- proof
  rw [Length.eq.Get_0.of.GtLength_0 h]
  simp

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h : s.length > 0)
  (X : NDArray α s)
  (i : Fin s[0]) :
-- imply
  i < X.length := by
-- proof
  cases s with
  | nil => simp at h
  | cons n s => exact i.isLt


-- created on 2025-11-01
-- updated on 2026-12-08
