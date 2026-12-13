import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {f g : α → β → Prop}
  {A B : Set α}
-- given
  (h₀ : ∃ M, ∀ x ∈ A, f x M)
  (h₁ : ∃ N, ∀ x ∈ B, g x N) :
-- imply
  ∃ M N, ∀ x ∈ A ∩ B, f x M ∧ g x N := by
-- proof
  obtain ⟨M, hM⟩ := h₀
  obtain ⟨N, hN⟩ := h₁
  exists M, N
  intro x hx
  exact ⟨hM x hx.left, hN x hx.right⟩


-- created on 2019-02-24
-- updated on 2026-12-14
