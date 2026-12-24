import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q r : Prop} :
-- imply
  (p ∧ r) ∨ q → (p ∨ q) ∧ (r ∨ q) :=
-- proof
  fun h => h.elim
    (fun hpr => ⟨Or.inl hpr.1, Or.inl hpr.2⟩)
    (fun hq => ⟨Or.inr hq, Or.inr hq⟩)


-- created on 2019-05-05
-- updated on 2026-12-15
