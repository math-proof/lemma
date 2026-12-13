import Initialize.Tactic.Attr.Basic


@[path]
private lemma collect
-- given
  (h : p ∨ q ∧ r ∧ s) :
-- imply
  (q ∨ p) ∧ (r ∨ p) ∧ (s ∨ p) := by
-- proof
  obtain hp | ⟨hq, hr, hs⟩ := h
  · exact ⟨Or.inr hp, Or.inr hp, Or.inr hp⟩
  · exact ⟨Or.inl hq, Or.inl hr, Or.inl hs⟩


-- created on 2022-01-28
-- updated on 2026-12-13
