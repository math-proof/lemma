import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q : α → ι → Prop}
-- given
  (h₀ : ∀ x : α, ∀ i : ι, p x i)
  (h₁ : ∀ x : α, ∃ j : ι, q x j) :
-- imply
  ∀ x : α, ∃ j, ∀ i : ι, p x i ∧ q x j := by
-- proof
  intro x
  obtain ⟨j, hq⟩ := h₁ x
  exact ⟨j, fun i => ⟨h₀ x i, hq⟩⟩


-- created on 2018-12-03
-- updated on 2026-12-13
