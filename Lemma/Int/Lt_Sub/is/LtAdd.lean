import Initialize.Tactic.Attr.Basic


@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma left
  [AddCommGroup α] [LT α] [AddLeftStrictMono α]
-- given
  (a b c : α) :
-- imply
  b < c - a ↔ a + b < c :=
-- proof
  lt_sub_iff_add_lt'


/--
attribute generated:
- [path](?lemma=Int.Lt_Sub.is.LtAdd)
- [comm](?lemma=Int.Lt_Sub.is.LtAdd)
- [mp](?lemma=Int.Lt_Sub.is.LtAdd)
- [mpr](?lemma=Int.Lt_Sub.is.LtAdd)
- [mp.comm](?lemma=Int.Lt_Sub.is.LtAdd)
- [mpr.comm](?lemma=Int.Lt_Sub.is.LtAdd)
- [comm.is](?lemma=Int.Lt_Sub.is.LtAdd)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
  [AddCommGroup α] [LT α] [AddRightStrictMono α]
-- given
  (a b c : α) :
-- imply
  a < c - b ↔ a + b < c :=
-- proof
  lt_sub_iff_add_lt


-- created on 2025-11-13
