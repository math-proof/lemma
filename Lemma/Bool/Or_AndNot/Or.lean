import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
-- given
  (h : p ∨ q) :
-- imply
  p ∨ (¬p ∧ q) :=
-- proof
  (Classical.em p).elim
    (fun hp => Or.inl hp)
    (fun hnp => Or.inr ⟨hnp, h.resolve_left hnp⟩)


-- created on 2018-01-05
-- updated on 2026-12-15
