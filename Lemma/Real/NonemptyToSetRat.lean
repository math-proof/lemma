module
public import Mathlib
public import Abbrev.Real.SetRat


public lemma Real.toSet_Rat_nonempty
-- given
  (x : ℝ) :
-- imply
  x.toSet_Rat.Nonempty := by
-- proof
  obtain ⟨q,_,hq⟩ := exists_rat_btwn (sub_one_lt x)
  exact ⟨q, hq⟩


-- created on 2027-01-02
