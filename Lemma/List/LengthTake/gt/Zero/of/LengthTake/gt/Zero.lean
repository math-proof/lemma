module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
  {s : List α}
  {n : ℕ}
-- given
  (h : (s.take n).length > 0) :
-- imply
  s.length > 0 := by
-- proof
  by_contra h'
  simp at h'
  rw [h'] at h
  simp at h


-- created on 2025-06-15
-- updated on 2026-11-29
