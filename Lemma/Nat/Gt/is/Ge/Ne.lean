import Lemma.Nat.Lt.is.Le.Ne
open Nat


/--
attribute generated:
- [path](?lemma=Nat.Gt.is.Ge.Ne)
- [comm](?lemma=Nat.Gt.is.Ge.Ne)
- [mp](?lemma=Nat.Gt.is.Ge.Ne)
- [mpr](?lemma=Nat.Gt.is.Ge.Ne)
-/
@[path, comm, mp, mpr]
private lemma main
  [LinearOrder α]
  {a b : α} :
-- imply
  a > b ↔ a ≥ b ∧ a ≠ b := by
-- proof
  simp [Lt.is.Le.Ne]
  grind


-- created on 2025-04-18
-- updated on 2026-11-21
