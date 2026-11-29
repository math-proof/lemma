import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.Sub.eq.Zero.is.Eq)
- [comm](?lemma=Int.Sub.eq.Zero.is.Eq)
- [mp](?lemma=Int.Sub.eq.Zero.is.Eq)
- [mpr](?lemma=Int.Sub.eq.Zero.is.Eq)
- [mp.mt](?lemma=Int.Sub.eq.Zero.is.Eq)
- [mpr.mt](?lemma=Int.Sub.eq.Zero.is.Eq)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma main
  [AddGroup α]
-- given
  (a b : α) :
-- imply
  a - b = 0 ↔ a = b :=
-- proof
  sub_eq_zero


-- created on 2025-03-20
-- updated on 2026-10-26
