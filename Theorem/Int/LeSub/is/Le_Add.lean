module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr

public section


@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private theorem left
  [AddCommGroup α] [LE α] [AddLeftMono α]
-- given
  (a b c : α) :
-- imply
  c - a ≤ b ↔ c ≤ a + b :=
-- proof
  sub_le_iff_le_add'


/--
| attributes | lemma |
| :---: | :---: |
| path | Int.LeSub.is.Le_Add |
| comm | Int.Le_Add.is.LeSub |
| mp   | Int.Le_Add.of.LeSub |
| mpr  | Int.LeSub.of.Le_Add |
| mp.comm | Int.GeAdd.of.Ge_Sub |
| mpr.comm | Int.Ge_Sub.of.GeAdd |
| comm.is | Int.Ge_Sub.is.GeAdd |
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private theorem main
  [AddGroup α] [LE α] [AddRightMono α]
-- given
  (a b c : α) :
-- imply
  c - b ≤ a ↔ c ≤ a + b :=
-- proof
  sub_le_iff_le_add


-- created on 2025-10-16
