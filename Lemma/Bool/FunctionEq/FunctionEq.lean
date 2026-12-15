import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {a b : α}
  {p : α → Prop}
-- given
  (h : a = b → p b) :
-- imply
  a = b → p a := by
-- proof
  intro hab
  simpa [hab] using h hab


-- created on 2018-07-22
