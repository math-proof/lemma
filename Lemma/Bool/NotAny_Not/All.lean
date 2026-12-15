import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p : α → Prop}
-- given
  (h : ∀ x : α, p x) :
-- imply
  ¬∃ x : α, ¬p x := by
-- proof
  intro ⟨x, hx⟩
  exact hx (h x)


-- created on 2025-04-06
