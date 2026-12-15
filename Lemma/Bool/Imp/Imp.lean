module
public import Initialize.Tactic.Attr.Basic


@[path]
private lemma right
  {p q r : Prop}
-- given
  (h₀ : p → q)
  (h₁ : r → p) :
-- imply
  r → q :=
-- proof
  fun h : r =>
    h₀ (h₁ h)

@[path]
private lemma main
  {p q r : Prop}
-- given
  (h₀ : p → q)
  (h₁ : q → r) :
-- imply
  p → r :=
-- proof
  fun h : p =>
    h₁ (h₀ h)


-- created on 2018-02-01
-- updated on 2026-12-10
