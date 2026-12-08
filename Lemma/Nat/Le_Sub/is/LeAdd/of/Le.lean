module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Lean.Meta.Expr


/--
attribute generated:
- [path](?lemma=Nat.Le_Sub.is.LeAdd.of.Le)
- [comm](?lemma=Nat.LeAdd.is.Le_Sub.of.Le)
- [mp](?lemma=Nat.LeAdd.of.Le_Sub.Le)
- [mpr](?lemma=Nat.Le_Sub.of.LeAdd.Le)
- [mp.comm](?lemma=Nat.Ge_Add.of.GeSub.Le)
- [mpr.comm](?lemma=Nat.GeSub.of.Ge_Add.Le)
- [comm.is 1](?lemma=Nat.GeSub.is.Ge_Add.of.Ge)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is 1]
private lemma main
  {b c : ℕ}
-- given
  (h : b ≤ c)
  (a : ℕ) :
-- imply
  a ≤ c - b ↔ a + b ≤ c :=
-- proof
  Nat.le_sub_iff_add_le h

/--
attribute generated:
- [path](?lemma=Nat.Le_Sub.is.LeAdd.of.Le.left)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is 1]
private lemma left
  {a c : ℕ}
-- given
  (h : a ≤ c)
  (b : ℕ) :
-- imply
  b ≤ c - a ↔ a + b ≤ c :=
-- proof
  Nat.le_sub_iff_add_le' h


-- created on 2025-06-21
-- updated on 2026-12-08
