import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {A : Set α}
  {B : Set β}
  {f : α → β → Prop}
-- given
  (h : ∀ y, ∀ x ∈ A, f x y ∨ y ∉ B) :
-- imply
  ∀ y ∈ B, ∀ x ∈ A, f x y :=
-- proof
  fun y hy x hx => (h y x hx).resolve_right (not_not.mpr hy)

@[path]
private lemma of_or_notin
  {p : α → Prop}
  {A : Set α}
-- given
  (h : ∀ x, p x ∨ x ∉ A) :
-- imply
  ∀ x ∈ A, p x := by
-- proof
  intro x hx
  exact (h x).resolve_right (not_not.mpr hx)


-- created on 2018-12-12
-- updated on 2026-12-13
