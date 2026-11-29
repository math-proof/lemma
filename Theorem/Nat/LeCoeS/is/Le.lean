module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr

public section


/--
attribute generated:
- [path](?lemma=Nat.LeCoeS.is.Le)
- [comm](?lemma=Nat.LeCoeS.is.Le)
- [mp](?lemma=Nat.LeCoeS.is.Le)
- [mpr](?lemma=Nat.LeCoeS.is.Le)
- [mp.comm](?lemma=Nat.LeCoeS.is.Le)
- [mpr.comm](?lemma=Nat.LeCoeS.is.Le)
- [comm.is](?lemma=Nat.LeCoeS.is.Le)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private theorem main
  [AddMonoidWithOne R] [PartialOrder R] [AddLeftMono R] [ZeroLEOneClass R]
  [CharZero R]
-- given
  (a b : ℕ) :
-- imply
  (a : R) ≤ (b : R) ↔ a ≤ b :=
-- proof
  Nat.cast_le


-- created on 2025-03-29
-- updated on 2026-10-26
