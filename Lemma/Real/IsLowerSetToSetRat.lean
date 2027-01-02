module
public import Mathlib
public import Abbrev.Real.SetRat


public lemma Real.toSet_Rat_lower
-- given
  (x : ℝ) :
-- imply
  IsLowerSet x.toSet_Rat := by
-- proof
  exact fun _ _ h hr ↦ lt_of_le_of_lt (Rat.cast_le.mpr h) (show (_ : ℝ) < x from hr)


-- created on 2027-01-02
