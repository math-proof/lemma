import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q : Prop}
-- given
  (h : p → q) :
-- imply
  ¬p ∨ q :=
-- proof
  Classical.byCases (fun hp : p => Or.inr (h hp)) (fun hp : ¬p => Or.inl hp)


-- created on 2018-01-01
-- updated on 2026-12-15
