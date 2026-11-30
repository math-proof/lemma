module
public import Initialize.Tactic.Attr.Basic
public section


/--
attribute generated:
- [path](?lemma=Int.Sub.gt.Zero.is.Lt)
- [comm](?lemma=Int.Sub.gt.Zero.is.Lt)
- [mp](?lemma=Int.Sub.gt.Zero.is.Lt)
- [mpr](?lemma=Int.Sub.gt.Zero.is.Lt)
-/
@[path, comm, mp, mpr]
private lemma main
  [AddGroup α] [LT α] [AddRightStrictMono α]
  {a b : α} :
-- imply
  b - a > 0 ↔ a < b :=
-- proof
  sub_pos


-- created on 2024-11-25
-- updated on 2026-11-30
