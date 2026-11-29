module

public import Initialize.Tactic.Attr.Basic

public section


/--
attribute generated:
- [path](?lemma=Bool.NotAnd.is.OrNotS)
- [comm](?lemma=Bool.NotAnd.is.OrNotS)
- [mp](?lemma=Bool.NotAnd.is.OrNotS)
- [mpr](?lemma=Bool.NotAnd.is.OrNotS)
-/
@[comm, mp, mpr]
public theorem Bool.NotAnd.is.OrNotS :
-- imply
  ¬(p ∧ q) ↔ ¬p ∨ ¬q := by
-- proof
  grind


-- created on 2024-07-01
-- updated on 2026-10-26
