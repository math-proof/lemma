module
public import Mathlib
public import Abbrev.Real.SetRat


public lemma Real.toSet_Rat_bounded
-- given
  (x : ℝ) :
-- imply
  BddAbove x.toSet_Rat := by
-- proof
  obtain ⟨q,hq,_⟩ := exists_rat_btwn (lt_add_one x)
  exact ⟨q, fun r hr ↦ Rat.cast_le.mp ((show (r : ℝ) < x from hr).trans hq).le⟩


-- created on 2027-01-02
