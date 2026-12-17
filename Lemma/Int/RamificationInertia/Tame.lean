module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RamificationInertia.Tame
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Algebra


/--
[isResidueSeparableAt_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/Tame.lean)
-/
@[path]
private lemma main
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime] :
-- imply
  IsResidueSeparableAt R q ↔
    letI := Localization.AtPrime.algebraOfLiesOver (q.under R) q
    Algebra.IsSeparable (q.under R).ResidueField q.ResidueField :=
-- proof
  Iff.rfl

/--
[isTamelyRamifiedAt_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/Tame.lean)
-/
@[path]
private lemma isTamelyRamifiedAt_iff_eq
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime] :
-- imply
  IsTamelyRamifiedAt R q ↔
    IsResidueSeparableAt R q ∧
    ¬ ringChar q.ResidueField ∣ q.ramificationIdx R :=
-- proof
  Iff.rfl

/--
[isWildlyRamifiedAt_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/Tame.lean)
-/
@[path]
private lemma isWildlyRamifiedAt_iff_eq
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime] :
-- imply
  IsWildlyRamifiedAt R q ↔ ¬ IsTamelyRamifiedAt R q :=
-- proof
  Iff.rfl

/--
[isTamelyRamifiedAt_mk](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/Tame.lean)
-/
@[path]
private lemma isTamelyRamifiedAt_mk_eq
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime]
-- given
  (h₀ : IsResidueSeparableAt R q)
  (h₁ : ¬ ringChar q.ResidueField ∣ q.ramificationIdx R) :
-- imply
  IsTamelyRamifiedAt R q :=
-- proof
  ⟨h₀, h₁⟩

/--
[IsTamelyRamifiedAt.isSeparable](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/Tame.lean)
-/
@[path]
private lemma IsTamelyRamifiedAt_isSeparable_eq
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime]
-- given
  (h₀ : IsTamelyRamifiedAt R q) :
-- imply
  IsResidueSeparableAt R q :=
-- proof
  h₀.1

/--
[IsTamelyRamifiedAt.not_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/Tame.lean)
-/
@[path]
private lemma IsTamelyRamifiedAt_not_dvd_eq
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime]
-- given
  (h₀ : IsTamelyRamifiedAt R q) :
-- imply
  ¬ ringChar q.ResidueField ∣ q.ramificationIdx R :=
-- proof
  h₀.2

/--
[isWildlyRamifiedAt_iff_char_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/Tame.lean)
-/
@[path]
private lemma isWildlyRamifiedAt_iff_char_dvd_eq
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime]
-- given
  (h₀ : IsResidueSeparableAt R q) :
-- imply
  IsWildlyRamifiedAt R q ↔ ringChar q.ResidueField ∣ q.ramificationIdx R := by
-- proof
  constructor
  ·
    intro h
    by_contra h₁
    exact h ⟨h₀, h₁⟩
  ·
    intro h₁ h
    exact h.2 h₁

/--
[isWildlyRamifiedAt_of_char_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/Tame.lean)
-/
@[path]
private lemma isWildlyRamifiedAt_of_char_dvd_eq
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime]
-- given
  (h₀ : ringChar q.ResidueField ∣ q.ramificationIdx R) :
-- imply
  IsWildlyRamifiedAt R q :=
-- proof
  fun h => h.2 h₀

/--
[isWildlyRamifiedAt_of_not_isResidueSeparableAt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/Tame.lean)
-/
@[path]
private lemma isWildlyRamifiedAt_of_not_isResidueSeparableAt_eq
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime]
-- given
  (h₀ : ¬ IsResidueSeparableAt R q) :
-- imply
  IsWildlyRamifiedAt R q :=
-- proof
  fun h => h₀ h.1

/--
[isResidueSeparableAt_of_isUnramifiedAt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/Tame.lean)
-/
@[path]
private lemma isResidueSeparableAt_of_isUnramifiedAt_eq
  [CommRing R] [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S]
  {q : Ideal S} [q.IsPrime] [Algebra.IsUnramifiedAt R q] :
-- imply
  IsResidueSeparableAt R q := by
-- proof
  let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  exact (inferInstance : Algebra.IsSeparable (q.under R).ResidueField q.ResidueField)

/--
[isTamelyRamifiedAt_of_isUnramifiedAt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/Tame.lean)
-/
@[path]
private lemma isTamelyRamifiedAt_of_isUnramifiedAt_eq
  [CommRing R] [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S]
  {q : Ideal S} [q.IsPrime] [Algebra.IsUnramifiedAt R q] :
-- imply
  IsTamelyRamifiedAt R q := by
-- proof
  refine ⟨isResidueSeparableAt_of_isUnramifiedAt_eq (R := R) (q := q), ?_⟩
  rw [q.ramificationIdx_eq_one R]
  exact fun h => CharP.ringChar_ne_one (Nat.eq_one_of_dvd_one h)

/--
[isTamelyRamifiedAt_iff_isSeparable_of_charZero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RamificationInertia/Tame.lean)
-/
@[path]
private lemma isTamelyRamifiedAt_iff_isSeparable_of_charZero_eq
  [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
  {q : Ideal S} [q.IsPrime]
-- given
  (h₀ : ringChar q.ResidueField = 0) :
-- imply
  IsTamelyRamifiedAt R q ↔ IsResidueSeparableAt R q := by
-- proof
  rw [isTamelyRamifiedAt_iff_eq (R := R) (q := q), h₀]
  refine and_iff_left (fun h₁ => ?_)
  exact (q.ramificationIdx_pos R).ne' (Nat.zero_dvd.mp h₁)


public abbrev Algebra.isResidueSeparableAt_iff
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime] :
  IsResidueSeparableAt R q ↔
    letI := Localization.AtPrime.algebraOfLiesOver (q.under R) q
    Algebra.IsSeparable (q.under R).ResidueField q.ResidueField :=
  main

public abbrev Algebra.isTamelyRamifiedAt_iff
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime] :
  IsTamelyRamifiedAt R q ↔
    IsResidueSeparableAt R q ∧
    ¬ ringChar q.ResidueField ∣ q.ramificationIdx R :=
  isTamelyRamifiedAt_iff_eq

public abbrev Algebra.isWildlyRamifiedAt_iff
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime] :
  IsWildlyRamifiedAt R q ↔ ¬ IsTamelyRamifiedAt R q :=
  isWildlyRamifiedAt_iff_eq

public abbrev Algebra.isTamelyRamifiedAt_mk
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime]
  (hsep : IsResidueSeparableAt R q)
  (hchar : ¬ ringChar q.ResidueField ∣ q.ramificationIdx R) :
  IsTamelyRamifiedAt R q :=
  isTamelyRamifiedAt_mk_eq hsep hchar

public abbrev Algebra.IsTamelyRamifiedAt.isSeparable
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime]
  (h : IsTamelyRamifiedAt R q) :
  IsResidueSeparableAt R q :=
  IsTamelyRamifiedAt_isSeparable_eq h

public abbrev Algebra.IsTamelyRamifiedAt.not_dvd
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime]
  (h : IsTamelyRamifiedAt R q) :
  ¬ ringChar q.ResidueField ∣ q.ramificationIdx R :=
  IsTamelyRamifiedAt_not_dvd_eq h

public abbrev Algebra.isWildlyRamifiedAt_iff_char_dvd
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime]
  (hsep : IsResidueSeparableAt R q) :
  IsWildlyRamifiedAt R q ↔ ringChar q.ResidueField ∣ q.ramificationIdx R :=
  isWildlyRamifiedAt_iff_char_dvd_eq hsep

public abbrev Algebra.isWildlyRamifiedAt_of_char_dvd
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime]
  (hdvd : ringChar q.ResidueField ∣ q.ramificationIdx R) :
  IsWildlyRamifiedAt R q :=
  isWildlyRamifiedAt_of_char_dvd_eq hdvd

public abbrev Algebra.isWildlyRamifiedAt_of_not_isResidueSeparableAt
  [CommRing R] [CommRing S] [Algebra R S]
  {q : Ideal S} [q.IsPrime]
  (h : ¬ IsResidueSeparableAt R q) :
  IsWildlyRamifiedAt R q :=
  isWildlyRamifiedAt_of_not_isResidueSeparableAt_eq h

public abbrev Algebra.isResidueSeparableAt_of_isUnramifiedAt
  [CommRing R] [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S]
  {q : Ideal S} [q.IsPrime] [Algebra.IsUnramifiedAt R q] :
  IsResidueSeparableAt R q :=
  isResidueSeparableAt_of_isUnramifiedAt_eq

public abbrev Algebra.isTamelyRamifiedAt_of_isUnramifiedAt
  [CommRing R] [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S]
  {q : Ideal S} [q.IsPrime] [Algebra.IsUnramifiedAt R q] :
  IsTamelyRamifiedAt R q :=
  isTamelyRamifiedAt_of_isUnramifiedAt_eq

public abbrev Algebra.isTamelyRamifiedAt_iff_isSeparable_of_charZero
  [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
  {q : Ideal S} [q.IsPrime]
  (hchar : ringChar q.ResidueField = 0) :
  IsTamelyRamifiedAt R q ↔ IsResidueSeparableAt R q :=
  isTamelyRamifiedAt_iff_isSeparable_of_charZero_eq hchar


-- created on 2026-10-20
-- updated on 2026-12-16
