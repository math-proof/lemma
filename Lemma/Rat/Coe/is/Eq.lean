import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Rat.Coe.is.Eq)
- [comm](?lemma=Rat.Coe.is.Eq)
- [mp](?lemma=Rat.Coe.is.Eq)
- [mpr](?lemma=Rat.Coe.is.Eq)
- [mp.mt](?lemma=Rat.Coe.is.Eq)
- [mpr.mt](?lemma=Rat.Coe.is.Eq)
-/
@[path, comm, mp, mpr, mp.mt, mpr.mt]
private lemma main
  [DivisionRing R]
  [CharZero R]
  {a b : ℚ} :
-- imply
  (a : R) = (b : R) ↔ a = b :=
-- proof
  Rat.cast_inj


-- created on 2025-10-08
