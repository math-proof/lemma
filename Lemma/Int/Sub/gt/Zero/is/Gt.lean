module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Lemma.Int.Sub.gt.Zero.is.Lt
open Int
public section


/--
attribute generated:
- [path](?lemma=Int.Sub.gt.Zero.is.Gt)
- [comm](?lemma=Int.Sub.gt.Zero.is.Gt)
- [mp](?lemma=Int.Sub.gt.Zero.is.Gt)
- [mpr](?lemma=Int.Sub.gt.Zero.is.Gt)
-/
@[path, comm, mp, mpr]
private lemma main
  [AddGroup α] [LT α] [AddRightStrictMono α]
  {a b : α} :
-- imply
  b - a > 0 ↔ b > a :=
-- proof
  Sub.gt.Zero.is.Lt


-- created on 2025-08-02
-- updated on 2026-11-30
