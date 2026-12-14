import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q : α → β → Prop}
-- given
  (y : β)
  (h : ∀ x z, p x z → q x z) :
-- imply
  ∀ x, p x y → q x y := by
-- proof
  intro x hxy
  exact h x y hxy


-- created on 2019-09-01
