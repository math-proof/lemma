import Initialize.Tactic.Attr.Basic


@[path]
private lemma subst
  {p : Prop}
  {a b : α}
  {P : α → Prop}
-- given
  (h : a = b ∧ p → P a) :
-- imply
  a = b ∧ p → P b := by
-- proof
  intro hab
  rw [← hab.1]
  exact h hab

@[path]
private lemma main
  {p : Prop}
  {a b : α}
  {P : α → Prop}
-- given
  (h : a = b ∧ p → P a) :
-- imply
  a = b ∧ p → P b := by
-- proof
  intro hab
  rw [← hab.1]
  exact h hab


-- created on 2026-09-27
-- updated on 2026-12-14
