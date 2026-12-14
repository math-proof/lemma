import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {f g : α → β}
-- given
  (h : f = g) :
-- imply
  f ≍ g := by
-- proof
  have := h
  aesop

@[path]
private lemma bfn
  {f g : α → β → γ}
-- given
  (h : f = g) :
-- imply
  f ≍ g := by
-- proof
  have := h
  aesop


-- created on 2025-07-15
-- updated on 2026-12-14
