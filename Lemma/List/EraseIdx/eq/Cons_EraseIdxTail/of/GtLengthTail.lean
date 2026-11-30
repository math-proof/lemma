module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public section


@[path]
private lemma main
  {s : List α}
-- given
  (h : i < s.tail.length)
  (default : α):
-- imply
  s.eraseIdx i.succ = s.headD default :: s.tail.eraseIdx i := by
-- proof
  cases s
  ·
    contradiction
  ·
    rfl


-- created on 2025-06-09
-- updated on 2026-11-29
