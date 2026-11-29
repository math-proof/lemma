import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Int.LeCoeS.is.Le)
- [comm](?lemma=Int.LeCoeS.is.Le)
- [mp](?lemma=Int.LeCoeS.is.Le)
- [mpr](?lemma=Int.LeCoeS.is.Le)
- [mp.comm](?lemma=Int.LeCoeS.is.Le)
- [mpr.comm](?lemma=Int.LeCoeS.is.Le)
- [comm.is](?lemma=Int.LeCoeS.is.Le)
-/
@[path, comm, mp, mpr, mp.comm, mpr.comm, comm.is]
private lemma main
  [AddCommGroupWithOne R] [PartialOrder R] [AddLeftMono R] [ZeroLEOneClass R]
  [NeZero (1 : R)]
-- given
  (a b : ℤ) :
-- imply
  (a : R) ≤ (b : R) ↔ a ≤ b :=
-- proof
  Int.cast_le


-- created on 2025-10-16
