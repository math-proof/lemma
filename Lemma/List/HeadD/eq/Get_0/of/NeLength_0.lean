module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : s.length ≠ 0)
  (default : α):
-- imply
  s.headD default = s.get ⟨0, Nat.pos_of_ne_zero h⟩ := by
-- proof
  cases s with
  | nil => simp at h
  | cons hd tl => rfl


-- created on 2024-07-01
-- updated on 2026-11-29
