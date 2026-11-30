module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public section


@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is, is.comm, mp.mt, mpr.mt]
private lemma left
  [AddCommGroup α]
-- given
  (d x y : α) :
-- imply
  y - d = x ↔ y = d + x := by
-- proof
  aesop

/--
attribute generated:
- [path](?lemma=Int.EqSub.is.Eq_Add)
- [comm](?lemma=Int.EqSub.is.Eq_Add)
- [mp](?lemma=Int.EqSub.is.Eq_Add)
- [mpr](?lemma=Int.EqSub.is.Eq_Add)
- [mp.comm](?lemma=Int.EqSub.is.Eq_Add)
- [mpr.comm](?lemma=Int.EqSub.is.Eq_Add)
- [comm.is](?lemma=Int.EqSub.is.Eq_Add)
- [is.comm](?lemma=Int.EqSub.is.Eq_Add)
- [mp.mt](?lemma=Int.EqSub.is.Eq_Add)
- [mpr.mt](?lemma=Int.EqSub.is.Eq_Add)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is, is.comm, mp.mt, mpr.mt]
private lemma main
  [AddGroup α]
-- given
  (d x y : α) :
-- imply
  y - x = d ↔ y = d + x := by
-- proof
  aesop


-- created on 2025-04-26
-- updated on 2026-11-30
