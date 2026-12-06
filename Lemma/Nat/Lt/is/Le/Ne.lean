module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Lt.is.Le.Ne)
- [comm](?lemma=Nat.Le.Ne.is.Lt)
- [mp](?lemma=Nat.Le.Ne.of.Lt)
- [mpr](?lemma=Nat.Lt.of.Le.Ne)
-/
@[path, comm, mp, mpr]
private lemma main
  [LinearOrder α]
  {a b : α} :
-- imply
  a < b ↔ a ≤ b ∧ a ≠ b := by
-- proof
  grind


-- created on 2025-11-13
-- updated on 2026-12-06
