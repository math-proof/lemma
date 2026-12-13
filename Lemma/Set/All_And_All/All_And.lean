import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {A : Set α}
  {f g : α → Prop}
-- given
  (h : ∀ x ∈ A, f x ∧ g x) :
-- imply
  ∀ x ∈ A, f x ∧ ∀ x ∈ A, g x := by
-- proof
  intro x hx
  exact ⟨(h x hx).1, fun y hy => (h y hy).2⟩


-- created on 2018-10-01
-- updated on 2026-12-13
