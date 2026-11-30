module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length > 0) :
-- imply
  s.take 1 = [s[0]] := by
-- proof
  obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_length_pos h
  rfl


-- created on 2025-06-17
-- updated on 2026-11-29
