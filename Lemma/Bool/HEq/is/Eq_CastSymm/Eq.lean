import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {a : α}
  {b : β}
-- given
  (h : α = β) :
-- imply
  a ≍ b ↔ a = cast h.symm b := by
-- proof
  aesop


-- created on 2025-07-16
-- updated on 2026-12-14
