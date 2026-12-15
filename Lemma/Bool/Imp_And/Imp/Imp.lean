import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
-- given
  (h₀ : p → q)
  (h₁ : p → r) :
-- imply
  p → q ∧ r := by
-- proof
    -- Assume p to prove q ∧ r
  intro h
  exact ⟨h₀ h, h₁ h⟩


-- created on 2018-02-01
