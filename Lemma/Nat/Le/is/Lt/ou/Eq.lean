module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Theorem.Lean.Meta.Expr


/--
attribute generated:
- [path](?lemma=Nat.Le.is.Lt.ou.Eq)
- [comm](?lemma=Nat.Le.is.Lt.ou.Eq)
- [mp](?lemma=Nat.Le.is.Lt.ou.Eq)
- [mpr](?lemma=Nat.Le.is.Lt.ou.Eq)
- [mp.comm](?lemma=Nat.Le.is.Lt.ou.Eq)
-/
@[path, comm, mp, mpr, mp.comm]
private lemma main
  [PartialOrder α]
-- given
  (a b : α) :
-- imply
  a ≤ b ↔ a < b ∨ a = b :=
-- proof
  le_iff_lt_or_eq


-- created on 2025-03-29
-- updated on 2026-12-07
