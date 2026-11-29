import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.Le0Sub.is.Ge)
- [comm](?lemma=Int.Le0Sub.is.Ge)
- [mp](?lemma=Int.Le0Sub.is.Ge)
- [mpr](?lemma=Int.Le0Sub.is.Ge)
- [mp.comm](?lemma=Int.Le0Sub.is.Ge)
- [mpr.comm](?lemma=Int.Le0Sub.is.Ge)
- [comm.is](?lemma=Int.Le0Sub.is.Ge)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
  [AddGroup α] [LE α] [AddRightMono α]
  {x y : α} :
-- imply
  x - y ≥ 0 ↔ x ≥ y :=
-- proof
  sub_nonneg


-- created on 2018-07-03
-- updated on 2026-10-26
