module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=Nat.Coe.is.Eq)
- [comm](?lemma=Nat.Coe.is.Eq)
- [mp](?lemma=Nat.Coe.is.Eq)
- [mpr](?lemma=Nat.Coe.is.Eq)
-/
@[path, comm, mp, mpr]
private lemma main
  [AddMonoidWithOne R]
  [CharZero R]
  {a b : ℕ} :
-- imply
  (a : R) = (b : R) ↔ a = b :=
-- proof
  Nat.cast_inj


-- created on 2025-04-11
-- updated on 2026-11-29
