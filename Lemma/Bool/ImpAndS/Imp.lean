import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
-- given
  (h : p → q)
  (r : Prop) :
-- imply
  p ∧ r → q ∧ r := by
-- proof
  intro ⟨hp, hr⟩
  exact ⟨h hp, hr⟩

@[path]
private lemma left
-- given
  (h : p → q)
  (r : Prop) :
-- imply
  r ∧ p → r ∧ q := by
-- proof
  intro ⟨hr, hp⟩
  exact ⟨hr, h hp⟩


-- created on 2018-03-31
