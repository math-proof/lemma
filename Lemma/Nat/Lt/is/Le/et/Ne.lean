module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Nat.Lt.is.Le.et.Ne)
- [comm](?lemma=Nat.Le.et.Ne.is.Lt)
- [mp](?lemma=Nat.Le.et.Ne.of.Lt)
- [mpr](?lemma=Nat.Lt.of.Le.et.Ne)
-/
@[path, comm, mp, mpr]
private lemma main
  [LinearOrder α]
  {a b : α} :
-- imply
  a < b ↔ a ≤ b ∧ a ≠ b := by
-- proof
  grind


-- Compatibility for callers using the original names.
public section
alias Nat.Lt.is.Le.Ne := Nat.Lt.is.Le.et.Ne
alias Nat.Le.Ne.is.Lt := Nat.Le.et.Ne.is.Lt
alias Nat.Le.Ne.of.Lt := Nat.Le.et.Ne.of.Lt
alias Nat.Lt.of.Le.Ne := Nat.Lt.of.Le.et.Ne
end


-- created on 2025-11-13
-- updated on 2026-12-30
