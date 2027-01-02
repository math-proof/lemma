module
public import Lemma.Nat.NonemptyToSetR
public import Lemma.Nat.BddAboveToSetR
public import Abbrev.Real.DedekindCut
public import Abbrev.DedekindCut.Real
@[expose] public section


/-- The isomorphism between the Mathlib reals and Dedekind cuts. -/
noncomputable abbrev Real.equivCut : ℝ ≃ Chapter5.DedekindCut where
  toFun := Real.toCut
  invFun := Chapter5.DedekindCut.toR
  left_inv := by
    intro x
    apply le_antisymm
    · apply csSup_le x.toCut.toSet_R_nonempty
      rintro _ ⟨r,hr,rfl⟩
      exact (show (r : ℝ) < x from hr).le
    · by_contra! h
      obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
      exact hr.not_ge (le_csSup x.toCut.toSet_R_bounded ⟨r,hr',rfl⟩)
  right_inv := by
    intro c
    suffices h : c.toR.toCut.E = c.E by
      generalize c.toR.toCut = d at *
      cases c
      cases d
      cases h
      rfl
    ext q
    change (q : ℝ) < sSup c.toSet_R ↔ q ∈ c.E
    constructor
    · intro h
      obtain ⟨_, ⟨r,hr,rfl⟩, hqr⟩ := exists_lt_of_lt_csSup c.toSet_R_nonempty h
      exact c.lower (Rat.cast_lt.mp hqr).le hr
    · intro h
      obtain ⟨r,hr,hqr⟩ := c.nomax q h
      exact lt_of_lt_of_le (Rat.cast_lt.mpr hqr) (le_csSup c.toSet_R_bounded ⟨r,hr,rfl⟩)
