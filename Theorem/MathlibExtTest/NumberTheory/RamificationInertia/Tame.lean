/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/NumberTheory/RamificationInertia/Tame.lean -/
module

public import Def.NumberTheory.RamificationInertia.Tame
public import Lemma.Int.RamificationInertia.Tame
open Int

public section

variable (R : Type*) {S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable (q : Ideal S) [q.IsPrime]


-- The helper unfolds to separability under the canonical local algebra.
example : Algebra.IsResidueSeparableAt R q ↔
    (letI := Localization.AtPrime.algebraOfLiesOver (q.under R) q;
    Algebra.IsSeparable (q.under R).ResidueField q.ResidueField) :=
  Algebra.isResidueSeparableAt_iff (R := R) (q := q)

-- Tame ramification: constructor and projections.
example (hsep : Algebra.IsResidueSeparableAt R q)
    (hchar : ¬ ringChar q.ResidueField ∣ q.ramificationIdx R) :
    Algebra.IsTamelyRamifiedAt R q :=
  Algebra.isTamelyRamifiedAt_mk (R := R) (q := q) hsep hchar

example (htame : Algebra.IsTamelyRamifiedAt R q) :
    Algebra.IsResidueSeparableAt R q ∧
      ¬ ringChar q.ResidueField ∣ q.ramificationIdx R :=
  ⟨htame.isSeparable, htame.not_dvd⟩

-- Wild ramification from characteristic divisibility alone: no separability
-- hypothesis is needed on this branch.
example (hdvd : ringChar q.ResidueField ∣ q.ramificationIdx R) :
    Algebra.IsWildlyRamifiedAt R q :=
  Algebra.isWildlyRamifiedAt_of_char_dvd (R := R) (q := q) hdvd

-- Wild ramification from residue inseparability: the other complement branch.
example (h : ¬ Algebra.IsResidueSeparableAt R q) :
    Algebra.IsWildlyRamifiedAt R q :=
  Algebra.isWildlyRamifiedAt_of_not_isResidueSeparableAt (R := R) (q := q) h

example (hsep : Algebra.IsResidueSeparableAt R q)
    (hwild : Algebra.IsWildlyRamifiedAt R q) :
    ringChar q.ResidueField ∣ q.ramificationIdx R :=
  (Algebra.isWildlyRamifiedAt_iff_char_dvd (R := R) (q := q) hsep).mp hwild

-- Wild ramification is the complement of tame ramification.
example (hwild : Algebra.IsWildlyRamifiedAt R q)
    (htame : Algebra.IsTamelyRamifiedAt R q) : False :=
  (Algebra.isWildlyRamifiedAt_iff (R := R) (q := q)).mp hwild htame

-- Residue separability at an unramified prime, under the weaker
-- `EssFiniteType` hypothesis.
example [Algebra.EssFiniteType R S] [Algebra.IsUnramifiedAt R q] :
    Algebra.IsResidueSeparableAt R q :=
  Algebra.isResidueSeparableAt_of_isUnramifiedAt (R := R) (q := q)

-- Unramified primes are tamely ramified, under the weaker `EssFiniteType`
-- hypothesis.
example [Algebra.EssFiniteType R S] [Algebra.IsUnramifiedAt R q] :
    Algebra.IsTamelyRamifiedAt R q :=
  Algebra.isTamelyRamifiedAt_of_isUnramifiedAt (R := R) (q := q)

-- Characteristic-zero specialization, both directions.
example [Module.Finite R S] (hchar : ringChar q.ResidueField = 0)
    (hsep : Algebra.IsResidueSeparableAt R q) :
    Algebra.IsTamelyRamifiedAt R q :=
  (Algebra.isTamelyRamifiedAt_iff_isSeparable_of_charZero (R := R) (q := q) hchar).mpr hsep

example [Module.Finite R S] (hchar : ringChar q.ResidueField = 0)
    (htame : Algebra.IsTamelyRamifiedAt R q) :
    Algebra.IsResidueSeparableAt R q :=
  (Algebra.isTamelyRamifiedAt_iff_isSeparable_of_charZero (R := R) (q := q) hchar).mp htame

-- Characteristic-zero hypothesis discharged from `CharZero`.
example [Module.Finite R S] [CharZero q.ResidueField]
    (hsep : Algebra.IsResidueSeparableAt R q) :
    Algebra.IsTamelyRamifiedAt R q :=
  (Algebra.isTamelyRamifiedAt_iff_isSeparable_of_charZero (R := R) (q := q)
    ringChar.eq_zero).mpr hsep

