module
public import Mathlib.Algebra.Group.Basic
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
- [comm](?lemma=Int.Eq_Add.is.EqSub)
- [mp](?lemma=Int.Eq_Add.of.EqSub)
- [mpr](?lemma=Int.EqSub.of.Eq_Add)
- [mp.comm](?lemma=Int.EqAdd.of.Eq_Sub)
- [mpr.comm](?lemma=Int.Eq_Sub.of.EqAdd)
- [comm.is](?lemma=Int.Eq_Sub.is.EqAdd)
- [is.comm](?lemma=Int.EqAdd.is.Eq_Sub)
- [mp.mt](?lemma=Int.NeSub.of.Ne_Add)
- [mpr.mt](?lemma=Int.Ne_Add.of.NeSub)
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
-- updated on 2026-12-04
