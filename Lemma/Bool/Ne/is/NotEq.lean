module
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=Bool.Ne.is.NotEq)
- [comm](?lemma=Bool.Ne.is.NotEq)
- [mp](?lemma=Bool.Ne.is.NotEq)
- [mpr](?lemma=Bool.Ne.is.NotEq)
-/
@[path, comm, mp, mpr]
private lemma main
  {a b : α} :
-- imply
  a ≠ b ↔ ¬a = b := by
-- proof
  constructor <;>
  ·
    intro h h_eq
    contradiction


-- created on 2025-04-20
-- updated on 2026-11-30
