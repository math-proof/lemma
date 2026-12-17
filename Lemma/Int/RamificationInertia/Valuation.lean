module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open Ideal.IsDedekindDomain IsDiscreteValuationRing


/--
[emultiplicity_maximalIdeal_span_eq_addVal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RamificationInertia/Valuation.lean)
-/
@[path]
private lemma main
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {x : R} :
-- imply
  emultiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {x}) = addVal R x := by
-- proof
  obtain ⟨ϖ, hϖ⟩ := exists_irreducible R
  rw [hϖ.maximalIdeal_eq, Ideal.emultiplicity_span_eq_emultiplicity, addVal,
    multiplicity_addValuation_apply]
  exact
    emultiplicity_eq_of_associated_left
      (associated_of_irreducible R
        (Classical.choose_spec (exists_prime R)).irreducible hϖ)

/--
[emultiplicity_map_eq_ramificationIdx_mul_of_prime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RamificationInertia/Valuation.lean)

Port of the old generic prime-case proof to the current unprimed `ramificationIdx` API.
-/
@[path]
private lemma emultiplicity_map_eq_ramificationIdx_mul_of_prime_path
  [CommRing A] [CommRing B] [Algebra A B]
  [IsDedekindDomain A] [IsDedekindDomain B] [FaithfulSMul A B]
  {p I : Ideal A} {q : Ideal B} [q.LiesOver p]
-- given
  (h₀ : Irreducible p) (h₁ : Prime I) (h₂ : Irreducible q) :
-- imply
  emultiplicity q (I.map (algebraMap A B)) =
    (q.ramificationIdx A : ℕ∞) * emultiplicity p I := by
-- proof
  have hI0 : I.map (algebraMap A B) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot h₁.ne_zero
  if hpeq : p = I then
    subst hpeq
    simp [(FiniteMultiplicity.of_prime_left h₀.prime h₀.ne_zero).emultiplicity_self,
      ramificationIdx_eq_normalizedFactors_count p q hI0,
      UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors h₂ hI0]
  else
    rw [emultiplicity_eq_zero_of_irreducible_ne h₀ h₁.irreducible hpeq, mul_zero]
    exact emultiplicity_map_eq_zero_of_ne h₀ h₁ hpeq

/--
[emultiplicity_map_eq_ramificationIdx_mul_general](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RamificationInertia/Valuation.lean)

Port of the old generic-ideal induction to the current unprimed `ramificationIdx` API.
The public name ends in `_general` because the unprimed
`emultiplicity_map_eq_ramificationIdx_mul` name is taken by the deprecated alias of the old
primed statement.
-/
@[path]
private lemma emultiplicity_map_eq_ramificationIdx_mul_general_path
  [CommRing A] [CommRing B] [Algebra A B]
  [IsDedekindDomain A] [IsDedekindDomain B] [FaithfulSMul A B]
  {v I : Ideal A} {w : Ideal B} [w.LiesOver v]
-- given
  (h₀ : I ≠ ⊥) (h₁ : Irreducible v) (h₂ : Irreducible w) :
-- imply
  emultiplicity w (I.map (algebraMap A B)) =
    (w.ramificationIdx A : ℕ∞) * emultiplicity v I := by
-- proof
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => aesop
  | h₂ J hJ =>
    obtain rfl : J = ⊤ := by simpa using hJ
    simp_rw [Ideal.map_top,
      UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors h₂
        top_ne_bot,
      UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors h₁ h₀,
      ← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one]
    simp
  | h₃ J r hJ hr ih =>
    rw [Ideal.map_mul, emultiplicity_mul h₂.prime, emultiplicity_mul h₁.prime,
      ih hJ, mul_add,
      emultiplicity_map_eq_ramificationIdx_mul_of_prime_path h₁ hr h₂]

/--
[IsDiscreteValuationRing.addVal_algebraMap_eq_ramificationIdx_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RamificationInertia/Valuation.lean)
-/
@[path]
private lemma addVal_algebraMap_eq_ramificationIdx_mul_path
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] [Module.IsTorsionFree A B] [IsLocalHom (algebraMap A B)]
  {x : A} :
-- imply
  IsDiscreteValuationRing.addVal B (algebraMap A B x) =
    ((IsLocalRing.maximalIdeal B).ramificationIdx A : ℕ∞) * IsDiscreteValuationRing.addVal A x := by
-- proof
  have hp_bot : IsLocalRing.maximalIdeal A ≠ ⊥ := IsDiscreteValuationRing.not_a_field A
  have hq_bot : IsLocalRing.maximalIdeal B ≠ ⊥ := IsDiscreteValuationRing.not_a_field B
  have hAprime : (IsLocalRing.maximalIdeal A).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal A).isPrime
  have hBprime : (IsLocalRing.maximalIdeal B).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal B).isPrime
  have hp_irr : Irreducible (IsLocalRing.maximalIdeal A) :=
    (Ideal.prime_of_isPrime hp_bot hAprime).irreducible
  have hw_irr : Irreducible (IsLocalRing.maximalIdeal B) :=
    (Ideal.prime_of_isPrime hq_bot hBprime).irreducible
  let p := IsLocalRing.maximalIdeal A
  let q := IsLocalRing.maximalIdeal B
  have hp_map : p.map (algebraMap A B) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot hp_bot
  have hq_dvd : q ∣ p.map (algebraMap A B) :=
    Ideal.dvd_iff_le.mpr <| Ideal.map_le_iff_le_comap.mpr (q.over_def p).le
  have he : q.ramificationIdx A ≠ 0 := by
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p q hp_map]
    exact ne_of_gt ((dvd_iff_multiplicity_pos
      (FiniteMultiplicity.of_prime_left hw_irr.prime hp_map)).mpr hq_dvd)
  if hx : x = 0 then
    subst hx
    rw [map_zero, IsDiscreteValuationRing.addVal_zero,
      IsDiscreteValuationRing.addVal_zero]
    exact (ENat.mul_top (by exact_mod_cast he)).symm
  else
    rw [← main, ← main, ← Set.image_singleton, ← Ideal.map_span]
    exact
      emultiplicity_map_eq_ramificationIdx_mul_general_path
        (fun h => hx (Ideal.span_singleton_eq_bot.mp h)) hp_irr hw_irr

/--
[IsLocalRing.isUnit_natCast_iff_ringChar_not_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RamificationInertia/Valuation.lean)
-/
@[path]
private lemma isUnit_natCast_iff_ringChar_not_dvd_path
  [CommRing R] [IsLocalRing R]
  {n : ℕ} :
-- imply
  IsUnit (n : R) ↔ ¬ ringChar (IsLocalRing.ResidueField R) ∣ n := by
-- proof
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast, ne_eq, ringChar.spec]


/--
[emultiplicity_maximalIdeal_span_eq_addVal](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RamificationInertia/Valuation.lean)
-/
public abbrev IsDiscreteValuationRing.emultiplicity_maximalIdeal_span_eq_addVal
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {x : R} :
-- imply
  emultiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {x}) = addVal R x :=
  _root_.main

/--
[emultiplicity_map_eq_ramificationIdx_mul_of_prime](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RamificationInertia/Valuation.lean)
-/
public abbrev Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx_mul_of_prime
  {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [IsDedekindDomain A] [IsDedekindDomain B] [FaithfulSMul A B]
  {p I : Ideal A} {q : Ideal B}
-- given
  (hp : Irreducible p) (hI : Prime I) (hq : Irreducible q)
  [q.LiesOver p] :
-- imply
  emultiplicity q (I.map (algebraMap A B)) =
    (q.ramificationIdx A : ℕ∞) * emultiplicity p I :=
  _root_.emultiplicity_map_eq_ramificationIdx_mul_of_prime_path hp hI hq

/--
[emultiplicity_map_eq_ramificationIdx_mul_general](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RamificationInertia/Valuation.lean)
-/
public abbrev Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx_mul_general
  {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [IsDedekindDomain A] [IsDedekindDomain B] [FaithfulSMul A B]
  {v : Ideal A} {w : Ideal B} {I : Ideal A}
-- given
  (hI : I ≠ ⊥) (hv : Irreducible v) (hw : Irreducible w)
  [w.LiesOver v] :
-- imply
  emultiplicity w (I.map (algebraMap A B)) =
    (w.ramificationIdx A : ℕ∞) * emultiplicity v I :=
  _root_.emultiplicity_map_eq_ramificationIdx_mul_general_path hI hv hw

/--
[IsDiscreteValuationRing.addVal_algebraMap_eq_ramificationIdx_mul](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RamificationInertia/Valuation.lean)
-/
public abbrev IsDiscreteValuationRing.addVal_algebraMap_eq_ramificationIdx_mul
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
  [Algebra A B] [Module.IsTorsionFree A B] [IsLocalHom (algebraMap A B)]
  {x : A} :
-- imply
  IsDiscreteValuationRing.addVal B (algebraMap A B x) =
    ((IsLocalRing.maximalIdeal B).ramificationIdx A : ℕ∞) * IsDiscreteValuationRing.addVal A x :=
  addVal_algebraMap_eq_ramificationIdx_mul_path

/--
[IsLocalRing.isUnit_natCast_iff_ringChar_not_dvd](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/RingTheory/RamificationInertia/Valuation.lean)
-/
public abbrev IsLocalRing.isUnit_natCast_iff_ringChar_not_dvd
  [CommRing R] [IsLocalRing R]
  {n : ℕ} :
-- imply
  IsUnit (n : R) ↔ ¬ ringChar (IsLocalRing.ResidueField R) ∣ n :=
  isUnit_natCast_iff_ringChar_not_dvd_path


-- created on 2026-10-20
-- updated on 2026-12-17
