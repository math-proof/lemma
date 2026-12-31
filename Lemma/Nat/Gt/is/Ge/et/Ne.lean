module
public import Lemma.Nat.Lt.is.Le.et.Ne


/--
attribute generated:
- [path](?lemma=Nat.Gt.is.Ge.et.Ne)
- [comm](?lemma=Nat.Ge.et.Ne.is.Gt)
- [mp](?lemma=Nat.Ge.et.Ne.of.Gt)
- [mpr](?lemma=Nat.Gt.of.Ge.et.Ne)
-/
@[path, comm, mp, mpr]
private lemma main
  [LinearOrder α]
  {a b : α} :
-- imply
  a > b ↔ a ≥ b ∧ a ≠ b := by
-- proof
  simp [Nat.Lt.is.Le.et.Ne]
  grind


-- Compatibility for callers using the original names.
public section
alias Nat.Gt.is.Ge.Ne := Nat.Gt.is.Ge.et.Ne
alias Nat.Ge.Ne.is.Gt := Nat.Ge.et.Ne.is.Gt
alias Nat.Ge.Ne.of.Gt := Nat.Ge.et.Ne.of.Gt
alias Real.Lt0.Ne_0.Le0 := Nat.Gt.of.Ge.et.Ne
end


-- created on 2025-04-18
-- updated on 2026-12-30
