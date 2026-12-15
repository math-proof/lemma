import Initialize.Tactic.Attr.Basic


@[path]
private lemma binary
  [Decidable c]
  {p f g : α}
-- given
  (h : p = if c then f else g) :
-- imply
  c ∧ p = f ∨ ¬c ∧ p = g := by
-- proof
  if hc : c then
    left
    exact ⟨hc, by rw [h, ite_eq_left hc]⟩
  else
    right
    exact ⟨hc, by rw [h, ite_eq_right hc]⟩

@[path]
private lemma main
  [Decidable c]
  {p f g : α}
-- given
  (h : p = if c then f else g) :
-- imply
  c ∧ p = f ∨ ¬c ∧ p = g :=
-- proof
  binary h


-- created on 2018-01-07
-- updated on 2026-12-15
