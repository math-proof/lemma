import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {f : α → Prop}
-- given
  (h : f e) :
-- imply
  ∃ i : α, i = e ∧ f i :=
-- proof
  ⟨e, rfl, h⟩


-- created on 2019-02-26
-- updated on 2026-12-14
