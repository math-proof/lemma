import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q r : Prop}
-- given
  (h : (p ∨ q) ∧ r) :
-- imply
  (p ∧ r) ∨ (q ∧ r) :=
-- proof
  h.1.imp (fun hp => ⟨hp, h.2⟩) (fun hq => ⟨hq, h.2⟩)


-- created on 2020-02-18
-- updated on 2026-12-15
