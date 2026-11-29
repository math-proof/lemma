module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=Nat.Sub.gt.Zero.is.Gt)
- [comm](?lemma=Nat.Sub.gt.Zero.is.Gt)
- [mp](?lemma=Nat.Sub.gt.Zero.is.Gt)
- [mpr](?lemma=Nat.Sub.gt.Zero.is.Gt)
-/
@[path, comm, mp, mpr]
private lemma main
  [AddCommMonoid α] [LinearOrder α] [CanonicallyOrderedAdd α] [Sub α] [OrderedSub α]
  {a b : α} :
-- imply
  b - a > 0 ↔ b > a :=
-- proof
  tsub_pos_iff_lt


-- created on 2025-10-16
-- updated on 2026-11-29
