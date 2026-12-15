import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q : Prop}
-- given
  (h : p → q)
  (r : Prop):
-- imply
  r ∧ p → q := by
-- proof
  intro ⟨hr, hp⟩
  exact h hp

@[path]
private lemma Cond
  {p q c : Prop}
-- given
  (h₀ : c)
  (h₁ : p → q) :
-- imply
  p ∧ c → q := by
-- proof
  intro hpc
  exact h₁ (⟨hpc.1, h₀⟩ : p ∧ c).1


-- created on 2018-10-12
-- updated on 2026-10-26
-- updated on 2026-09-27
