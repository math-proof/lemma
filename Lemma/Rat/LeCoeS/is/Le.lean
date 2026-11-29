import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Rat.LeCoeS.is.Le)
- [comm](?lemma=Rat.LeCoeS.is.Le)
- [mp](?lemma=Rat.LeCoeS.is.Le)
- [mpr](?lemma=Rat.LeCoeS.is.Le)
- [mp.comm](?lemma=Rat.LeCoeS.is.Le)
- [mpr.comm](?lemma=Rat.LeCoeS.is.Le)
- [comm.is](?lemma=Rat.LeCoeS.is.Le)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
-- given
  (a b : ℚ) :
-- imply
  (a : R) ≤ (b : R) ↔ a ≤ b :=
-- proof
  Rat.cast_le


-- created on 2025-10-16
