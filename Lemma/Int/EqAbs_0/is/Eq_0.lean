import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.EqAbs_0.is.Eq_0)
- [comm](?lemma=Int.EqAbs_0.is.Eq_0)
- [mp](?lemma=Int.EqAbs_0.is.Eq_0)
- [mpr](?lemma=Int.EqAbs_0.is.Eq_0)
- [mp.mt](?lemma=Int.EqAbs_0.is.Eq_0)
- [mpr.mt](?lemma=Int.EqAbs_0.is.Eq_0)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma main
  [AddGroup α]
  [LinearOrder α]
  [AddLeftMono α]
  [AddRightMono α]
-- given
  (a : α) :
-- imply
  |a| = 0 ↔ a = 0 :=
-- proof
  abs_eq_zero


-- created on 2025-08-02
