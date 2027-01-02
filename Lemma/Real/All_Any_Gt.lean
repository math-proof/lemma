module
public import Mathlib
public import Abbrev.Real.SetRat


public lemma Real.toSet_Rat_nomax
-- given
  (x : ℝ) :
-- imply
  ∀ q ∈ x.toSet_Rat, ∃ r ∈ x.toSet_Rat, r > q := by
-- proof
  intro q hq
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show (q : ℝ) < x from hq)
  exact ⟨r, hr', Rat.cast_lt.mp hr⟩


-- created on 2027-01-02
