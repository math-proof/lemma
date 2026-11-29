import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Rat.Eq_Div.is.EqMul.of.Ne_0)
- [comm](?lemma=Rat.Eq_Div.is.EqMul.of.Ne_0)
- [mp](?lemma=Rat.Eq_Div.is.EqMul.of.Ne_0)
- [mpr](?lemma=Rat.Eq_Div.is.EqMul.of.Ne_0)
- [mp.comm](?lemma=Rat.Eq_Div.is.EqMul.of.Ne_0)
- [mpr.comm](?lemma=Rat.Eq_Div.is.EqMul.of.Ne_0)
- [comm.is](?lemma=Rat.Eq_Div.is.EqMul.of.Ne_0)
- [mp.mt](?lemma=Rat.Eq_Div.is.EqMul.of.Ne_0)
- [mpr.mt](?lemma=Rat.Eq_Div.is.EqMul.of.Ne_0)
- [is.mt](?lemma=Rat.Eq_Div.is.EqMul.of.Ne_0)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is, mp.mt, mpr.mt, is.mt]
private lemma main
  [GroupWithZero α]
  {b : α}
-- given
  (h₀ : b ≠ 0)
  (a c : α) :
-- imply
  a = c / b ↔ a * b = c :=
-- proof
  eq_div_iff h₀


@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is, mp.mt, mpr.mt, is.mt]
private lemma left
  [CommGroupWithZero α]
  {a : α}
-- given
  (h₀ : a ≠ 0)
  (c b : α):
-- imply
  b = c / a ↔ a * b = c := by
-- proof
  simpa [mul_comm] using eq_div_iff h₀


-- created on 2024-07-01
-- updated on 2026-10-26
