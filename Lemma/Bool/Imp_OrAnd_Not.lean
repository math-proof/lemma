import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p c : Prop} :
-- imply
  p → (p ∧ ¬c) ∨ c := by
-- proof
  intro hp
  if hc : c then
    exact Or.inr hc
  else
    exact Or.inl ⟨hp, hc⟩


-- created on 2021-08-08
-- updated on 2026-12-15
