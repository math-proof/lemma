import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.Imp.is.ImpAnd.ImpAnd_Not)
- [comm](?lemma=Bool.Imp.is.ImpAnd.ImpAnd_Not)
- [mp](?lemma=Bool.Imp.is.ImpAnd.ImpAnd_Not)
- [mpr](?lemma=Bool.Imp.is.ImpAnd.ImpAnd_Not)
-/
@[path, comm, mp, mpr]
private lemma main
  {p q r : Prop} :
-- imply
  p → q ↔ (p ∧ r → q) ∧ (p ∧ ¬r → q) := by
-- proof
  grind


-- created on 2023-10-03
-- updated on 2026-10-26
