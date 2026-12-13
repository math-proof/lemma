import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {A : Set α}
  {B : Set β}
  {p : α → β → Prop}
  {x : α}
-- given
  (h : ∀ x ∈ A, ∀ y ∈ B, p x y) :
-- imply
  ∀ y ∈ B, x ∉ A ∨ p x y := by
-- proof
  intro y hy
  if hx : x ∈ A then
    exact Or.inr (h x hx y hy)
  else
    exact Or.inl hx


-- created on 2018-12-19
-- updated on 2026-12-13
