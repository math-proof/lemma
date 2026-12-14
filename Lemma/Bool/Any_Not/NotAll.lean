import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p : α → Prop}
-- given
  (h : ¬∀ x : α, p x) :
-- imply
  ∃ x : α, ¬p x := by
-- proof
  have := h
  aesop


-- created on 2024-07-01
-- updated on 2026-12-14
