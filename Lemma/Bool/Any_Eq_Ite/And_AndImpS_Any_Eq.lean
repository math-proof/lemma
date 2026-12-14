import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [Decidable a] [Decidable b]
  {e f g k : β → α}
-- given
  (h : (a → ∃ x, e x = f x) ∧ (¬a ∧ b → ∃ x, e x = g x) ∧ (¬a ∧ ¬b → ∃ x, e x = k x)) :
-- imply
  ∃ x, e x = if a then f x else if b then g x else k x := by
-- proof
  if ha : a then
    obtain ⟨x, hx⟩ := h.1 ha
    exact ⟨x, by rwa [ite_eq_left ha]⟩
  else
    if hb : b then
      obtain ⟨x, hx⟩ := h.2.1 ⟨ha, hb⟩
      exact ⟨x, by rwa [ite_eq_right ha, ite_eq_left hb]⟩
    else
      obtain ⟨x, hx⟩ := h.2.2 ⟨ha, hb⟩
      exact ⟨x, by rwa [ite_eq_right ha, ite_eq_right hb]⟩


-- created on 2023-07-01
-- updated on 2026-12-14
