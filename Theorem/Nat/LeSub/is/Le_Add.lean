module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr

public section


/--
attribute generated:
- [path](?lemma=Nat.LeSub.is.Le_Add)
- [comm](?lemma=Nat.LeSub.is.Le_Add)
- [mp](?lemma=Nat.LeSub.is.Le_Add)
- [mpr](?lemma=Nat.LeSub.is.Le_Add)
- [mp.comm](?lemma=Nat.LeSub.is.Le_Add)
- [mpr.comm](?lemma=Nat.LeSub.is.Le_Add)
- [comm.is](?lemma=Nat.LeSub.is.Le_Add)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private theorem main
-- given
  (a b c : ℕ) :
-- imply
  c - b ≤ a ↔ c ≤ a + b :=
-- proof
  Nat.sub_le_iff_le_add


@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private theorem left
-- given
  (a b c : ℕ) :
-- imply
  c - a ≤ b ↔ c ≤ a + b :=
-- proof
  Nat.sub_le_iff_le_add'


-- created on 2024-11-27
-- updated on 2026-10-26
