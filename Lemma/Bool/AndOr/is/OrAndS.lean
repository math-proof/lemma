import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.AndOr.is.OrAndS)
- [comm](?lemma=Bool.AndOr.is.OrAndS)
- [mp](?lemma=Bool.AndOr.is.OrAndS)
- [mpr](?lemma=Bool.AndOr.is.OrAndS)
-/
@[path, comm, mp, mpr]
private lemma main :
-- imply
  (q ∨ r) ∧ p ↔ q ∧ p ∨ r ∧ p := by
-- proof
  grind


@[path, comm, mp, mpr]
private lemma apart :
-- imply
  (q ∨ r) ∧ p ↔ p ∧ q ∨ r ∧ p := by
-- proof
  grind


-- created on 2024-07-01
-- updated on 2026-10-26
