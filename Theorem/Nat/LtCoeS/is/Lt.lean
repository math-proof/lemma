module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr

public section

/--
| attributes | lemma |
| :---: | :---: |
| path | Nat.LtCoeS.is.Lt |
| comm | Nat.Lt.is.LtCoeS |
| mp   | Nat.Lt.of.LtCoeS |
| mpr  | Nat.LtCoeS.of.Lt |
| mp.comm | Nat.Gt.of.GtCoeS |
| mpr.comm | Nat.GtCoeS.of.Gt |
| comm.is | Nat.GtCoeS.is.Gt |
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
