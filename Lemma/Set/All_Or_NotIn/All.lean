import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {A : Set α}
  {B : Set β}
  {f : α → β → Prop}
-- given
  (h : ∀ y ∈ B, ∀ x ∈ A, f x y) :
-- imply
  ∀ y, ∀ x ∈ A, f x y ∨ y ∉ B := by
-- proof
  classical
  intro y x hx
  exact if hy : y ∈ B then Or.inl (h y hy x hx) else Or.inr hy


-- created on 2018-12-17
-- updated on 2026-12-13
