module
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Ideal.Over
public import Theorem.v1.Atlas.NumberTheoryI.code.CompleteFields.Part2
public import Lemma.Nat.Atlas.v1.NumberTheoryI.code.CompleteFields
open IsDedekindDomain UniformSpace
set_option maxHeartbeats 800000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/AdicCompletionAlgebra.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace AdicCompletionAlgebra

private theorem continuous_of_valuation_pow
    {K : Type*} {L : Type*} [Field K] [Field L]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    [v : Valued K Γ] [w : Valued L Γ]
    (hsurj : Function.Surjective v.v)
    (e : ℕ) (he : e ≠ 0)
    (f : K →+* L)
    (hfv : ∀ x, w.v (f x) = v.v x ^ e) :
    Continuous f := by
  apply continuous_of_continuousAt_zero f.toAddMonoidHom
  simp_rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _), true_and, forall_const]
  intro γ
  let M : Γ := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
  have hM : M ≠ 0 := by
    simp only [M, ne_eq, map_eq_zero]
    exact γ.ne_zero
  obtain ⟨y, hy⟩ := hsurj (min M 1)
  have hpos : 0 < v.v.restrict y := by
    rw [Valuation.restrict_pos_iff, hy]
    exact lt_min (zero_lt_iff.mpr hM) zero_lt_one
  use Units.mk0 _ hpos.ne'
  intro x hx
  simp only [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hx
  rw [hy] at hx
  obtain ⟨hxM, hx1⟩ := lt_min_iff.mp hx
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  change w.v (f x) < M
  rw [hfv]
  exact lt_of_le_of_lt (pow_le_of_le_one zero_le hx1.le he) hxM

end AdicCompletionAlgebra

theorem algebraMap_withVal_continuous_general
    {A : Type*} [CommRing A] [IsDedekindDomain A] [IsDomain A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    {L : Type*} [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    {B : Type*} [CommRing B] [IsDomain B] [IsDedekindDomain B]
    [Algebra A B] [Algebra B L] [IsScalarTower A B L]
    [IsIntegralClosure B A L] [IsFractionRing B L]
    (𝔭 : HeightOneSpectrum A)
    (𝔮 : HeightOneSpectrum B)
    (h𝔮_over_𝔭 : 𝔭.asIdeal ≤ Ideal.comap (algebraMap A B) 𝔮.asIdeal) :
    Continuous ((WithVal.equiv (𝔮.valuation L)).symm ∘
      (algebraMap K L) ∘ (WithVal.equiv (𝔭.valuation K)) :
      WithVal (𝔭.valuation K) → WithVal (𝔮.valuation L)) := by

  haveI : 𝔮.asIdeal.LiesOver 𝔭.asIdeal := by
    constructor
    exact le_antisymm h𝔮_over_𝔭
      ((𝔭.isPrime.isMaximal 𝔭.ne_bot).eq_of_le
        (Ideal.IsPrime.comap (algebraMap A B)).ne_top h𝔮_over_𝔭).ge

  haveI : FaithfulSMul A B := by
    constructor
    intro m₁ m₂ h
    have h1 := h 1
    simp only [Algebra.smul_def, mul_one] at h1
    have hAL : Function.Injective (algebraMap A L) := by
      intro x y hxy
      rw [IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A K L] at hxy
      exact (IsFractionRing.injective A K) ((algebraMap K L).injective hxy)
    have hBL : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
    have hAB : Function.Injective (algebraMap A B) := by
      intro a b hab
      apply hAL
      have ha : (algebraMap A L) a = (algebraMap B L) ((algebraMap A B) a) :=
        IsScalarTower.algebraMap_apply A B L a
      have hb : (algebraMap A L) b = (algebraMap B L) ((algebraMap A B) b) :=
        IsScalarTower.algebraMap_apply A B L b
      rw [ha, hb, hab]
    exact hAB h1

  have hval : ∀ x : K, 𝔮.valuation L (algebraMap K L x) =
      (𝔭.valuation K x) ^ (Ideal.ramificationIdx' 𝔭.asIdeal 𝔮.asIdeal) :=
    fun x => valuation_extends_with_ramificationIdx K L 𝔭 𝔮 x
  let e := Ideal.ramificationIdx' 𝔭.asIdeal 𝔮.asIdeal
  have he : e ≠ 0 :=
    Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver 𝔮.asIdeal 𝔭.ne_bot

  let f : WithVal (𝔭.valuation K) →+* WithVal (𝔮.valuation L) :=
    (WithVal.equiv (𝔮.valuation L)).symm.toRingHom.comp
      ((algebraMap K L).comp (WithVal.equiv (𝔭.valuation K)).toRingHom)
  show Continuous f

  have hfv : ∀ x : WithVal (𝔭.valuation K),
      @Valued.v (WithVal (𝔮.valuation L)) _ _ _ _ (f x) =
      (@Valued.v (WithVal (𝔭.valuation K)) _ _ _ _ x) ^ e := by
    intro x
    rw [← WithVal.val_apply_equiv (𝔮.valuation L)]
    show 𝔮.valuation L ((WithVal.equiv (𝔮.valuation L)) ((WithVal.equiv (𝔮.valuation L)).symm
      (algebraMap K L ((WithVal.equiv (𝔭.valuation K)) x)))) = _
    rw [RingEquiv.apply_symm_apply, hval, ← WithVal.val_apply_equiv (𝔭.valuation K)]

  refine AdicCompletionAlgebra.continuous_of_valuation_pow ?_ e he f hfv
  intro d
  obtain ⟨y, hy⟩ := 𝔭.valuation_surjective K d
  refine ⟨(WithVal.equiv (𝔭.valuation K)).symm y, ?_⟩
  rw [← WithVal.val_apply_equiv (𝔭.valuation K), RingEquiv.apply_symm_apply, hy]

namespace AdicCompletionAlgebra

theorem continuous_algebraMap_adicCompletion
    {A : Type*} [CommRing A] [IsDedekindDomain A] [IsDomain A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    {L : Type*} [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    {B : Type*} [CommRing B] [IsDomain B] [IsDedekindDomain B]
    [Algebra A B] [Algebra B L] [IsScalarTower A B L]
    [IsIntegralClosure B A L] [IsFractionRing B L]
    (𝔭 : HeightOneSpectrum A)
    (𝔮 : HeightOneSpectrum B)
    (h𝔮_over_𝔭 : 𝔭.asIdeal ≤ Ideal.comap (algebraMap A B) 𝔮.asIdeal) :
    Continuous ((algebraMap L (𝔮.adicCompletion L)).comp
      ((algebraMap K L).comp (WithVal.equiv (𝔭.valuation K)).toRingHom) :
      WithVal (𝔭.valuation K) → 𝔮.adicCompletion L) := by

  suffices h : Continuous ((fun z : WithVal (𝔮.valuation L) =>
      (z : 𝔮.adicCompletion L)) ∘
    ((WithVal.equiv (𝔮.valuation L)).symm ∘ (algebraMap K L) ∘
    (WithVal.equiv (𝔭.valuation K)))) by
    refine h.congr ?_
    intro x
    simp only [Function.comp, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    rw [HeightOneSpectrum.algebraMap_adicCompletion]
    simp
  exact ((HeightOneSpectrum.adicCompletion.continuous_ofCompletion L 𝔮).comp
    (Completion.continuous_coe _)).comp
    (algebraMap_withVal_continuous_general K 𝔭 𝔮 h𝔮_over_𝔭)

end AdicCompletionAlgebra
