import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Rat.Eq_0.is.EqInv_0)
- [comm](?lemma=Rat.Eq_0.is.EqInv_0)
- [mp](?lemma=Rat.Eq_0.is.EqInv_0)
- [mpr](?lemma=Rat.Eq_0.is.EqInv_0)
- [mp.mt](?lemma=Rat.Eq_0.is.EqInv_0)
- [mpr.mt](?lemma=Rat.Eq_0.is.EqInv_0)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma main
  [GroupWithZero α]
-- given
  (a : α) :
-- imply
  a = 0 ↔ a⁻¹ = 0 := by
-- proof
  simp_all


-- created on 2026-07-08
