import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q r s : Prop}
-- given
  (h : (q ∨ p) ∧ (r ∨ p) ∧ (s ∨ p)) :
-- imply
  p ∨ q ∧ r ∧ s := by
-- proof
  obtain ⟨hqp, hrp, hsp⟩ := h
  obtain hq | hp := hqp
  ·
    obtain hr | hp := hrp
    ·
      obtain hs | hp := hsp
      · exact Or.inr ⟨hq, hr, hs⟩
      · exact Or.inl hp
    · exact Or.inl hp
  · exact Or.inl hp


-- created on 2022-01-28
-- updated on 2026-12-13
