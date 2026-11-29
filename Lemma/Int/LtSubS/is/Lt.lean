import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.LtSubS.is.Lt)
- [comm](?lemma=Int.LtSubS.is.Lt)
- [mp](?lemma=Int.LtSubS.is.Lt)
- [mpr](?lemma=Int.LtSubS.is.Lt)
- [mp.comm](?lemma=Int.LtSubS.is.Lt)
- [mpr.comm](?lemma=Int.LtSubS.is.Lt)
- [comm.is](?lemma=Int.LtSubS.is.Lt)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
  [AddGroup α]
  [LT α]
  [AddRightStrictMono α]
-- given
  (x y c : α) :
-- imply
  x - c < y - c ↔ x < y :=
-- proof
  sub_lt_sub_iff_right c


@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma left
  [AddGroup α]
  [LT α]
  [AddLeftStrictMono α]
  [AddRightStrictMono α]
-- given
  (a b c : α) :
-- imply
  a - b < a - c ↔ c < b :=
-- proof
  sub_lt_sub_iff_left a


-- created on 2025-09-30
