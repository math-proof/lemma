import Initialize.Tactic.Attr.Basic


@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is, is.comm]
private lemma left
  [AddCommGroup α]
  [LT α]
  [AddLeftStrictMono α]
-- given
  (a b c : α) :
-- imply
  a - b < c ↔ a < b + c :=
-- proof
  sub_lt_iff_lt_add'


/--
attribute generated:
- [path](?lemma=Int.LtSub.is.Lt_Add)
- [comm](?lemma=Int.LtSub.is.Lt_Add)
- [mp](?lemma=Int.LtSub.is.Lt_Add)
- [mpr](?lemma=Int.LtSub.is.Lt_Add)
- [mp.comm](?lemma=Int.LtSub.is.Lt_Add)
- [mpr.comm](?lemma=Int.LtSub.is.Lt_Add)
- [comm.is](?lemma=Int.LtSub.is.Lt_Add)
- [is.comm](?lemma=Int.LtSub.is.Lt_Add)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is, is.comm]
private lemma main
  [AddGroup α]
  [LT α]
  [AddRightStrictMono α]
-- given
  (a b c : α) :
-- imply
  a - c < b ↔ a < b + c :=
-- proof
  sub_lt_iff_lt_add


-- created on 2025-11-13
