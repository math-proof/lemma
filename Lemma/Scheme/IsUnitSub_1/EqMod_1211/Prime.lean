import Initialize.Tactic.Attr.Basic


/--
[IsLocalRing_isUnit_natCast_guardPrime_sub_one_of_charP_three](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_IsLocalRing_isUnit_natCast_guardPrime_sub_one_of_charP_three.lean)
-/
@[path]
private lemma main
  [CommRing R] [IsLocalRing R] [CharP (IsLocalRing.ResidueField R) 3]
  {h₀ : ℕ}
-- given
  (h₁ : h₀.Prime)
  (h₂ : h₀ % 12 = 11) :
-- imply
  IsUnit ((h₀ - 1 : ℕ) : R) := by
-- proof
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
  intro h
  have hd := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField R) 3 _).mp h
  omega


-- created on 2026-10-03
-- updated on 2027-01-01
