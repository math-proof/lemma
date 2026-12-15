import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {a b : Prop}
-- given
  (h₀ : ¬b)
  (h₁ : a → b) :
-- imply
  ¬a :=
-- proof
  h₁.mt h₀


-- created on 2025-04-13
-- updated on 2026-12-15
