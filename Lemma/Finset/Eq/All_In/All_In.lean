import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {A B : Finset α}
-- given
  (h₀ : ∀ x ∈ A, x ∈ B)
  (h₁ : ∀ x ∈ B, x ∈ A) :
-- imply
  A = B := by
-- proof
  ext x
  exact ⟨fun hx => h₀ x hx, fun hx => h₁ x hx⟩


-- created on 2025-12-30
