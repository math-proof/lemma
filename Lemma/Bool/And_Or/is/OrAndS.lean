import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.And_Or.is.OrAndS)
- [comm](?lemma=Bool.And_Or.is.OrAndS)
- [mp](?lemma=Bool.And_Or.is.OrAndS)
- [mpr](?lemma=Bool.And_Or.is.OrAndS)
-/
@[path, comm, mp, mpr]
private lemma main :
-- imply
  p ∧ (q ∨ r) ↔ p ∧ q ∨ p ∧ r := by
-- proof
  grind


@[path, comm, mp, mpr]
private lemma apart :
-- imply
  p ∧ (q ∨ r) ↔ p ∧ q ∨ r ∧ p  := by
-- proof
  rw [And.comm (b := p)]
  apply main


-- created on 2018-01-21
