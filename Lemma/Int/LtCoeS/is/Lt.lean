module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr
public section


/--
attribute generated:
- [path](?lemma=Int.LtCoeS.is.Lt)
- [comm](?lemma=Int.LtCoeS.is.Lt)
- [mp](?lemma=Int.LtCoeS.is.Lt)
- [mpr](?lemma=Int.LtCoeS.is.Lt)
- [mp.comm](?lemma=Int.LtCoeS.is.Lt)
- [mpr.comm](?lemma=Int.LtCoeS.is.Lt)
- [comm.is](?lemma=Int.LtCoeS.is.Lt)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
  [AddCommGroupWithOne R] [PartialOrder R] [AddLeftMono R] [ZeroLEOneClass R]
  [NeZero (1 : R)]
-- given
  (a b : ℤ) :
-- imply
  (a : R) < (b : R) ↔ a < b :=
-- proof
  Int.cast_lt


-- created on 2025-10-16
-- updated on 2026-11-30
