import Initialize.Tactic.Attr.Basic


/--
the hypotheses are arranged in the constructor order of division a / b

attribute generated:
- [path](?lemma=Rat.Div.ne.Zero.of.Ne_0.Ne_0)
- [mt](?lemma=Rat.Div.ne.Zero.of.Ne_0.Ne_0)
- [mt 1](?lemma=Rat.Div.ne.Zero.of.Ne_0.Ne_0)
-/
@[path, mt, mt 1]
private lemma main
  [GroupWithZero α]
  {a b : α}
-- given
  (h₀ : a ≠ 0)
  (h₁ : b ≠ 0) :
-- imply
  a / b ≠ 0 := by
-- proof
  simp_all


-- created on 2025-03-30
