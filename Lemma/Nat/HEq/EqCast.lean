import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {a : α}
  {b : β}
-- given
  (h_eq : cast h a = b) :
-- imply
  a ≍ b := by
-- proof
  have := h_eq
  aesop


-- created on 2025-07-16
-- updated on 2026-12-14
