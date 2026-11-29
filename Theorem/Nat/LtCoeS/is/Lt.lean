module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr

public section

/--
attribute generated:
- [path](?lemma=Nat.LtCoeS.is.Lt)
- [comm](?lemma=Nat.LtCoeS.is.Lt)
- [mp](?lemma=Nat.LtCoeS.is.Lt)
- [mpr](?lemma=Nat.LtCoeS.is.Lt)
- [mp.comm](?lemma=Nat.LtCoeS.is.Lt)
- [mpr.comm](?lemma=Nat.LtCoeS.is.Lt)
- [comm.is](?lemma=Nat.LtCoeS.is.Lt)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
  [AddMonoidWithOne R] [PartialOrder R] [AddLeftMono R] [ZeroLEOneClass R]
  [CharZero R]
-- given
  (a b : ℕ) :
-- imply
  (a : R) < (b : R) ↔ a < b :=
-- proof
  Nat.cast_lt


-- created on 2025-03-29
-- updated on 2026-10-26
