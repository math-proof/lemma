module
public import Mathlib
public import Abbrev.DedekindCut.SetReal
open Chapter5


public lemma Chapter5.DedekindCut.toSet_R_bounded
-- given
  (c : DedekindCut) :
-- imply
  BddAbove c.toSet_R := by
-- proof
  obtain ⟨q, hq⟩ := c.bounded
  refine ⟨(q : ℝ), ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact Rat.cast_le.mpr (hq hr)


-- created on 2027-01-02
