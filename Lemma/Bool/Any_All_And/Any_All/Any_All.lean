import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {f : α → β → Prop}
  {g : α' → β' → Prop}
-- given
  (h₀ : ∃ M : β, ∀ x : α, f x M)
  (h₁ : ∃ N : β', ∀ y : α', g y N) :
-- imply
  ∃ N M, ∀ y : α', ∀ x : α, (f x M) ∧ (g y N) := by
-- proof
  obtain ⟨M, hM⟩ := h₀
  obtain ⟨N, hN⟩ := h₁
  exists N, M
  intro y x
  exact ⟨hM x, hN y⟩


-- created on 2019-02-24
-- updated on 2026-12-14
