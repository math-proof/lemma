import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Rat.LtCoeS.is.Lt)
- [comm](?lemma=Rat.LtCoeS.is.Lt)
- [mp](?lemma=Rat.LtCoeS.is.Lt)
- [mpr](?lemma=Rat.LtCoeS.is.Lt)
- [mp.comm](?lemma=Rat.LtCoeS.is.Lt)
- [mpr.comm](?lemma=Rat.LtCoeS.is.Lt)
- [comm.is](?lemma=Rat.LtCoeS.is.Lt)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
-- given
  (a b : ℚ) :
-- imply
  (a : R) < (b : R) ↔ a < b :=
-- proof
  Rat.cast_lt


-- created on 2025-10-16
