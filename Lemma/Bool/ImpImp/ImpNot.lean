import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {p q r : Prop}
-- given
  (h₀ : ¬p → r)
  (h₁ : q → r) :
-- imply
  (p → q) → r := by
-- proof
  intro h
  if hp : p then
    exact h₁ (h hp)
  else
    exact h₀ hp

@[path]
private lemma given
  {p q r : Prop}
-- given
  (h₀ : ¬p → r)
  (h₁ : q → r) :
-- imply
  (p → q) → r := by
-- proof
  intro h
  if hp : p then
    exact h₁ (h hp)
  else
    exact h₀ hp


-- created on 2019-06-23
