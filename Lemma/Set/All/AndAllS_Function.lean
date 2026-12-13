import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {A : Set α}
  {c f : α → Prop}
-- given
  (h : (∀ x ∈ A, c x → f x) ∧ ∀ x ∈ A, ¬c x → f x) :
-- imply
  ∀ x ∈ A, f x := by
-- proof
  intro x hx
  if hc : c x then
    exact h.1 x hx hc
  else
    exact h.2 x hx hc


-- created on 2018-12-06
-- updated on 2026-12-13
