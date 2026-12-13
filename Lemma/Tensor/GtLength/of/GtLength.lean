import Lemma.Tensor.Length.eq.Get_0.of.GtLength
open Tensor


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h : s.length > j)
  (X : Tensor α s)
  (i : Fin s[0]) :
-- imply
  i < X.length := by
-- proof
  rw [Length.eq.Get_0.of.GtLength h]
  simp

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h : s.length > j)
  (X : NDArray α s)
  (i : Fin s[0]) :
-- imply
  i < X.length := by
-- proof
  have hlen : X.length = s[0]'(Nat.zero_lt_of_lt h) := by
    cases s with
    | nil => simp at h
    | cons n s => rfl
  rw [hlen]
  simp


-- created on 2025-11-06
-- updated on 2026-12-13
