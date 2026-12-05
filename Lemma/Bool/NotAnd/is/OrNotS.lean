module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.NotAnd.is.OrNotS)
- [comm](?lemma=Bool.OrNotS.is.NotAnd)
- [mp](?lemma=Bool.OrNotS.of.NotAnd)
- [mpr](?lemma=Bool.NotAnd.of.OrNotS)
-/
@[path, comm, mp, mpr]
private lemma main :
-- imply
  ¬(p ∧ q) ↔ ¬p ∨ ¬q := by
-- proof
  grind


-- created on 2024-07-01
-- updated on 2026-12-05
