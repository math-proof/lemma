module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraNotes.code.IdealFactorization.Part2
open IdealFactorization UniqueFactorizationMonoid NumberField


/--
[numberField_ideal_factorization](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/IdealFactorization.lean)
-/
@[path]
private lemma main
  [Field K] [NumberField K]
  {I : Ideal (NumberField.RingOfIntegers K)}
-- given
  (hI : I ≠ ⊥) :
-- imply
  (∀ P ∈ normalizedFactors I, Prime P) ∧ Associated (normalizedFactors I).prod I :=
-- proof
  ⟨fun P hP => prime_of_normalized_factor P hP, prod_normalizedFactors hI⟩

/--
[ideal_mul_properties](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/IdealFactorization.lean)
-/
@[path]
private lemma mul_properties_aux
  [CommRing R] [IsDedekindDomain R] :
-- imply
  (∀ I I' J : Ideal R, J ≠ ⊥ → I * J = I' * J → I = I') ∧
    (∀ I J : Ideal R, I ≤ J → ∃ J' : Ideal R, I = J * J') := by
-- proof
  constructor
  ·
    intro I I' J hJ h
    exact mul_left_cancel₀ hJ (by rw [mul_comm, h, mul_comm])
  ·
    intro I J hIJ
    have hdvd : J ∣ I := Ideal.dvd_iff_le.mpr hIJ
    obtain ⟨J', hJ'⟩ := hdvd
    exact ⟨J', hJ'⟩

/--
[ideal_is_lattice](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/IdealFactorization.lean)
-/
@[path]
private lemma is_lattice_aux
  [CommRing R] [IsDomain R]
  [Module.Free ℤ R] [Module.Finite ℤ R]
  {I : Ideal R}
-- given
  (hI : I ≠ ⊥) :
-- imply
  Module.Free ℤ I ∧ Module.Finite ℤ I ∧ Module.finrank ℤ I = Module.finrank ℤ R := by
-- proof
  have b := Module.Free.chooseBasis ℤ R
  have hbasis := Submodule.basisOfPid b (I.restrictScalars ℤ)
  refine ⟨Module.Free.of_basis hbasis.2, Module.Finite.of_basis hbasis.2, ?_⟩
  exact (Submodule.finiteQuotient_iff (I.restrictScalars ℤ)).mp
    (I.finiteQuotientOfFreeOfNeBot hI)

/--
[similar_mul_right](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraNotes/code/IdealFactorization.lean)
-/
@[path]
private lemma similar_mul_right_aux
  [CommRing R] [IsDedekindDomain R]
  {I I' J : Ideal R}
-- given
  (h : IdealsSimilar I I') :
-- imply
  IdealsSimilar (I * J) (I' * J) := by
-- proof
  obtain ⟨a, b, ha, hb, hab⟩ := h
  exact ⟨a, b, ha, hb, by rw [← mul_assoc, ← mul_assoc, hab]⟩


-- created on 2026-10-23
-- updated on 2026-12-05
