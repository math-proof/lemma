import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.And_Imp.is.And_ImpAnd)
- [comm](?lemma=Bool.And_Imp.is.And_ImpAnd)
- [mp](?lemma=Bool.And_Imp.is.And_ImpAnd)
- [mpr](?lemma=Bool.And_Imp.is.And_ImpAnd)
-/
@[path, comm, mp, mpr]
private lemma main
  {p q r : Prop} :
-- imply
  p ∧ (q → r) ↔ p ∧ (p ∧ q → r) := by
-- proof
  grind


-- created on 2019-08-15
-- updated on 2026-10-26
