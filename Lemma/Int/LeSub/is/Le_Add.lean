module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr
public section


@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma left
  [AddCommGroup α] [LE α] [AddLeftMono α]
-- given
  (a b c : α) :
-- imply
  c - a ≤ b ↔ c ≤ a + b :=
-- proof
  sub_le_iff_le_add'

/--
attribute generated:
- [path](?lemma=Int.LeSub.is.Le_Add)
- [comm](?lemma=Int.LeSub.is.Le_Add)
- [mp](?lemma=Int.LeSub.is.Le_Add)
- [mpr](?lemma=Int.LeSub.is.Le_Add)
- [mp.comm](?lemma=Int.LeSub.is.Le_Add)
- [mpr.comm](?lemma=Int.LeSub.is.Le_Add)
- [comm.is](?lemma=Int.LeSub.is.Le_Add)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
  [AddGroup α] [LE α] [AddRightMono α]
-- given
  (a b c : α) :
-- imply
  c - b ≤ a ↔ c ≤ a + b :=
-- proof
  sub_le_iff_le_add


-- created on 2025-10-16
-- updated on 2026-11-30
