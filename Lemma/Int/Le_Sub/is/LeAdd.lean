import Initialize.Tactic.Attr.Basic


@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma left
  [AddCommGroup α] [LE α] [AddLeftMono α]
-- given
  (a b c : α) :
-- imply
  b ≤ c - a ↔ a + b ≤ c :=
-- proof
  le_sub_iff_add_le'


/--
attribute generated:
- [path](?lemma=Int.Le_Sub.is.LeAdd)
- [comm](?lemma=Int.Le_Sub.is.LeAdd)
- [mp](?lemma=Int.Le_Sub.is.LeAdd)
- [mpr](?lemma=Int.Le_Sub.is.LeAdd)
- [mp.comm](?lemma=Int.Le_Sub.is.LeAdd)
- [mpr.comm](?lemma=Int.Le_Sub.is.LeAdd)
- [comm.is](?lemma=Int.Le_Sub.is.LeAdd)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
  [AddGroup α] [LE α] [AddRightMono α]
-- given
  (a b c : α) :
-- imply
  a ≤ c - b ↔ a + b ≤ c :=
-- proof
  le_sub_iff_add_le


-- created on 2024-11-27
