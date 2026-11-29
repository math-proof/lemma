import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.LeSubS.is.Le)
- [comm](?lemma=Int.LeSubS.is.Le)
- [mp](?lemma=Int.LeSubS.is.Le)
- [mpr](?lemma=Int.LeSubS.is.Le)
- [mp.comm](?lemma=Int.LeSubS.is.Le)
- [mpr.comm](?lemma=Int.LeSubS.is.Le)
- [comm.is](?lemma=Int.LeSubS.is.Le)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
  [AddGroup α]
  [LE α]
  [AddRightMono α]
-- given
  (x y c : α) :
-- imply
  x - c ≤ y - c ↔ x ≤ y :=
-- proof
  sub_le_sub_iff_right c


-- created on 2025-05-14
-- updated on 2026-10-26
