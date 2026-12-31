module
import all Def.v1.Atlas.NumberTheoryI.code.AdicCompletionAlgebra.Part2
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Theorem.v1.Atlas.NumberTheoryI.code.GroupCounts.Part8
public import Theorem.Nat.Atlas.v1.NumberTheoryI.code.GroupCounts
public import Theorem.Nat.Atlas.v1.NumberTheoryI.code.AdicCompletionAlgebra
public import Theorem.Nat.Atlas.v1.NumberTheoryI.code.KroneckerWeberLocal2
public import Theorem.Nat.Atlas.v1.NumberTheoryI.code.ResidueFieldHelper
public import Theorem.Nat.Atlas.v1.NumberTheoryI.code.CyclotomicDVRInstances
public import Mathlib.RingTheory.Valuation.Extension
public import Mathlib.RingTheory.Valuation.Discrete.RankOne
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Theorem.v1.Atlas.NumberTheoryI.code.AdicCompletionAlgebra.Part3
public import Theorem.v1.Atlas.NumberTheoryI.code.KroneckerWeberLocal2.Part2
public import Theorem.v1.Atlas.NumberTheoryI.code.ResidueFieldHelper
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.RootsOfUnity.Lemmas
public import Instance.v1.Atlas.NumberTheoryI.code.CyclotomicDVRInstances
public import Def.v1.Atlas.NumberTheoryI.code.KroneckerWeber.Part4


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/KroneckerWeber.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

namespace KroneckerWeber

section

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u_A₈c u_K₈c u_L₈c u_B₈c in

set_option synthInstance.maxHeartbeats 400000 in
open IsDedekindDomain in
theorem isGalois_adicCompletion
    (A : Type u_A) [CommRing A] [IsDedekindDomain A] [IsDomain A]
    (K : Type u_K) [Field K] [Algebra A K] [IsFractionRing A K]
    (L : Type u_L) [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (B : Type u_B) [CommRing B] [IsDomain B] [IsDedekindDomain B]
    [Algebra A B] [Algebra B L] [IsScalarTower A B L]
    [IsIntegralClosure B A L]
    (𝔭 : HeightOneSpectrum A)
    (𝔮 : HeightOneSpectrum B)
    (h𝔮_over_𝔭 : 𝔭.asIdeal ≤ Ideal.comap (algebraMap A B) 𝔮.asIdeal)
    [IsFractionRing B L]
    [𝔮.asIdeal.LiesOver 𝔭.asIdeal]
    (hgal : IsGalois K L) :
    letI instAlg : Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L) := by
      exact instAlgebraAdicCompletionOfLiesOver (L := L) K 𝔭 𝔮 h𝔮_over_𝔭
    IsGalois (𝔭.adicCompletion K) (𝔮.adicCompletion L) := by
  letI : Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L) := by
      exact instAlgebraAdicCompletionOfLiesOver (L := L) K 𝔭 𝔮 h𝔮_over_𝔭


  haveI : (Valued.v : Valuation (𝔭.adicCompletion K)
      (WithZero (Multiplicative ℤ))).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne Valued.v (e := 2) (by norm_num)
  letI instNNF : NontriviallyNormedField (𝔭.adicCompletion K) :=
    Valued.toNontriviallyNormedField (𝔭.adicCompletion K) (WithZero (Multiplicative ℤ))

  haveI : (Valued.v : Valuation (𝔮.adicCompletion L)
      (WithZero (Multiplicative ℤ))).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne Valued.v (e := 2) (by norm_num)
  letI instNNF_L : NontriviallyNormedField (𝔮.adicCompletion L) :=
    Valued.toNontriviallyNormedField (𝔮.adicCompletion L) (WithZero (Multiplicative ℤ))

  haveI : ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L) := by
    apply continuousSMul_of_algebraMap
    show Continuous (AdicCompletionAlgebra.adicCompletionMap (L := L) K 𝔭 𝔮 h𝔮_over_𝔭)
    exact UniformSpace.Completion.continuous_extension.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion K 𝔭)

  haveI := isScalarTower_adicCompletion (L := L) K 𝔭 𝔮 h𝔮_over_𝔭

  let Φ := (Algebra.TensorProduct.lift
      (Algebra.algHom (𝔭.adicCompletion K) (𝔭.adicCompletion K) (𝔮.adicCompletion L))
      (Algebra.algHom K L (𝔮.adicCompletion L))
      (fun x y => mul_comm _ _)).toLinearMap
  have h_dense : DenseRange Φ := by
    apply Dense.mono _ (𝔮.denseRange_algebraMap L)
    intro a ⟨l, hl⟩
    exact ⟨1 ⊗ₜ[K] l, by simp [Φ, Algebra.algHom, hl]⟩
  have h_closed : IsClosed (Φ.range : Set (𝔮.adicCompletion L)) :=
    Submodule.closed_of_finiteDimensional Φ.range
  have h_surj : Function.Surjective Φ := by
    rw [← Set.range_eq_univ, ← LinearMap.coe_range,
      ← h_closed.closure_eq]
    exact h_dense.closure_range

  haveI hfd : FiniteDimensional (𝔭.adicCompletion K) (𝔮.adicCompletion L) :=
    Module.Finite.of_surjective Φ h_surj


  have hadjoin_top : Algebra.adjoin (𝔭.adicCompletion K)
      (Set.range (algebraMap L (𝔮.adicCompletion L))) = ⊤ := by

    let Φ_alg := Algebra.TensorProduct.lift
        (Algebra.algHom (𝔭.adicCompletion K) (𝔭.adicCompletion K) (𝔮.adicCompletion L))
        (Algebra.algHom K L (𝔮.adicCompletion L))
        (fun _ _ => mul_comm _ _)
    have h_surj_alg : Function.Surjective Φ_alg := h_surj
    rw [eq_top_iff]
    intro x hx
    clear hx
    obtain ⟨y, rfl⟩ := h_surj_alg x
    induction y using TensorProduct.induction_on
    · simp only [map_zero]; exact Subalgebra.zero_mem _
    · rename_i k l
      show Φ_alg (k ⊗ₜ[K] l) ∈ Algebra.adjoin (𝔭.adicCompletion K)
          (Set.range (algebraMap L (𝔮.adicCompletion L)))
      simp only [Φ_alg, Algebra.TensorProduct.lift_tmul]
      exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ k)
        (Algebra.subset_adjoin ⟨l, rfl⟩)
    · rename_i a b ha hb
      rw [map_add]
      exact Subalgebra.add_mem _ ha hb


  classical
  obtain ⟨p, hsep, hsplit⟩ := (IsGalois.tfae.out 1 4).mp hgal
  set_option maxHeartbeats 800000 in
  haveI : Polynomial.IsSplittingField (𝔭.adicCompletion K) (𝔮.adicCompletion L)
      (Polynomial.map (algebraMap K (𝔭.adicCompletion K)) p) := {
    splits' := by
      rw [Polynomial.map_map]
      have h1 := hsplit.splits'.map (algebraMap L (𝔮.adicCompletion L))
      rwa [Polynomial.map_map, show (algebraMap L (𝔮.adicCompletion L)).comp (algebraMap K L) =
        (algebraMap (𝔭.adicCompletion K) (𝔮.adicCompletion L)).comp
          (algebraMap K (𝔭.adicCompletion K)) from by
        rw [← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]] at h1

    adjoin_rootSet' := by
      rw [eq_top_iff, ← hadjoin_top]
      apply Algebra.adjoin_le
      intro x ⟨l, hl⟩; subst hl
      have hmem : l ∈ Algebra.adjoin K (p.rootSet L) :=
        hsplit.adjoin_rootSet' ▸ Algebra.mem_top
      have h1 : (algebraMap L (𝔮.adicCompletion L)) l ∈
          Subalgebra.map (IsScalarTower.toAlgHom K L (𝔮.adicCompletion L))
            (Algebra.adjoin K (p.rootSet L)) := ⟨l, hmem, rfl⟩
      rw [AlgHom.map_adjoin] at h1
      have h2 : Algebra.adjoin K
          ((IsScalarTower.toAlgHom K L (𝔮.adicCompletion L)) '' (p.rootSet L)) ≤
          (Algebra.adjoin (𝔭.adicCompletion K)
            ((IsScalarTower.toAlgHom K L (𝔮.adicCompletion L)) '' (p.rootSet L))).restrictScalars K := by
        apply Algebra.adjoin_le
        intro x hx; show x ∈ Algebra.adjoin (𝔭.adicCompletion K) _
        exact Algebra.subset_adjoin hx
      have h3 := h2 h1
      have himg : (IsScalarTower.toAlgHom K L (𝔮.adicCompletion L)) '' (p.rootSet L) ⊆
          (Polynomial.map (algebraMap K (𝔭.adicCompletion K)) p).rootSet (𝔮.adicCompletion L) := by
        intro y ⟨r, hr, hry⟩; subst hry
        simp only [Polynomial.rootSet, Finset.mem_coe, Multiset.mem_toFinset] at hr ⊢
        rw [Polynomial.mem_aroots] at hr ⊢
        refine ⟨Polynomial.map_ne_zero_iff (algebraMap K (𝔭.adicCompletion K)).injective |>.mpr hr.1, ?_⟩
        simp only [IsScalarTower.toAlgHom_apply, Polynomial.aeval_map_algebraMap,
                   Polynomial.aeval_algebraMap_apply (𝔮.adicCompletion L) r p, hr.2, map_zero]
      exact Algebra.adjoin_mono himg h3
  }
  exact @IsGalois.of_separable_splitting_field (𝔭.adicCompletion K) _ (𝔮.adicCompletion L) _ _
    (Polynomial.map (algebraMap K (𝔭.adicCompletion K)) p) this (hsep.map)

universe u_A u_K u_L u_B in

open IsDedekindDomain in
theorem adjoin_range_algebraMap_adicCompletion_eq_top
    (A : Type u_A) [CommRing A] [IsDedekindDomain A] [IsDomain A]
    (K : Type u_K) [Field K] [Algebra A K] [IsFractionRing A K]
    (L : Type u_L) [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (B : Type u_B) [CommRing B] [IsDomain B] [IsDedekindDomain B]
    [Algebra A B] [Algebra B L] [IsScalarTower A B L]
    [IsIntegralClosure B A L]
    (𝔭 : HeightOneSpectrum A)
    (𝔮 : HeightOneSpectrum B)
    (h𝔮_over_𝔭 : 𝔭.asIdeal ≤ Ideal.comap (algebraMap A B) 𝔮.asIdeal)
    [IsFractionRing B L]
    [𝔮.asIdeal.LiesOver 𝔭.asIdeal] :
    letI instAlg : Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L) := by
      exact instAlgebraAdicCompletionOfLiesOver (L := L) K 𝔭 𝔮 h𝔮_over_𝔭
    Algebra.adjoin (𝔭.adicCompletion K)
      (Set.range (algebraMap L (𝔮.adicCompletion L))) = ⊤ := by
  letI : Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L) := by
      exact instAlgebraAdicCompletionOfLiesOver (L := L) K 𝔭 𝔮 h𝔮_over_𝔭

  haveI : (Valued.v : Valuation (𝔭.adicCompletion K)
      (WithZero (Multiplicative ℤ))).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne Valued.v (e := 2) (by norm_num)
  letI instNNF : NontriviallyNormedField (𝔭.adicCompletion K) :=
    Valued.toNontriviallyNormedField (𝔭.adicCompletion K) (WithZero (Multiplicative ℤ))

  haveI : (Valued.v : Valuation (𝔮.adicCompletion L)
      (WithZero (Multiplicative ℤ))).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne Valued.v (e := 2) (by norm_num)
  letI instNNF_L : NontriviallyNormedField (𝔮.adicCompletion L) :=
    Valued.toNontriviallyNormedField (𝔮.adicCompletion L) (WithZero (Multiplicative ℤ))

  haveI : ContinuousSMul (𝔭.adicCompletion K) (𝔮.adicCompletion L) := by
    apply continuousSMul_of_algebraMap
    show Continuous (AdicCompletionAlgebra.adicCompletionMap (L := L) K 𝔭 𝔮 h𝔮_over_𝔭)
    exact UniformSpace.Completion.continuous_extension.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion K 𝔭)

  haveI := isScalarTower_adicCompletion (L := L) K 𝔭 𝔮 h𝔮_over_𝔭

  haveI hfd : FiniteDimensional (𝔭.adicCompletion K) (𝔮.adicCompletion L) := by
    let Φ := (Algebra.TensorProduct.lift
        (Algebra.algHom (𝔭.adicCompletion K) (𝔭.adicCompletion K) (𝔮.adicCompletion L))
        (Algebra.algHom K L (𝔮.adicCompletion L))
        (fun x y => mul_comm _ _)).toLinearMap
    have h_dense : DenseRange Φ := by
      apply Dense.mono _ (𝔮.denseRange_algebraMap L)
      intro a ⟨l, hl⟩
      exact ⟨1 ⊗ₜ[K] l, by simp [Φ, Algebra.algHom, hl]⟩
    have h_closed : IsClosed (Φ.range : Set (𝔮.adicCompletion L)) :=
      Submodule.closed_of_finiteDimensional Φ.range
    have h_surj : Function.Surjective Φ := by
      rw [← Set.range_eq_univ, ← LinearMap.coe_range,
        ← h_closed.closure_eq]
      exact h_dense.closure_range
    exact Module.Finite.of_surjective Φ h_surj

  set S := Algebra.adjoin (𝔭.adicCompletion K)
    (Set.range (algebraMap L (𝔮.adicCompletion L))) with hS_def

  haveI : FiniteDimensional (𝔭.adicCompletion K) S.toSubmodule :=
    Submodule.finiteDimensional_of_le le_top

  have hS_closed : IsClosed (S.toSubmodule : Set (𝔮.adicCompletion L)) :=
    Submodule.closed_of_finiteDimensional S.toSubmodule

  have hS_carrier : (S : Set (𝔮.adicCompletion L)) = (S.toSubmodule : Set (𝔮.adicCompletion L)) :=
    rfl

  have hS_closed' : IsClosed (S : Set (𝔮.adicCompletion L)) :=
    hS_carrier ▸ hS_closed

  have h_range_sub : Set.range (algebraMap L (𝔮.adicCompletion L)) ⊆ ↑S :=
    Algebra.subset_adjoin

  have h_dense : Dense (Set.range (algebraMap L (𝔮.adicCompletion L))) :=
    𝔮.denseRange_algebraMap L

  have hS_dense : Dense (S : Set (𝔮.adicCompletion L)) :=
    h_dense.mono h_range_sub

  have hS_eq_univ : (S : Set (𝔮.adicCompletion L)) = Set.univ := by
    rw [← hS_closed'.closure_eq, hS_dense.closure_eq]
  rw [SetLike.ext'_iff]
  simp [hS_eq_univ]

universe u_A u_K u_L u_B in

open IsDedekindDomain in
theorem thm_11_23_part6_galois_implication
    (A : Type u_A) [CommRing A] [IsDedekindDomain A] [IsDomain A]
    (K : Type u_K) [Field K] [Algebra A K] [IsFractionRing A K]
    (L : Type u_L) [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (B : Type u_B) [CommRing B] [IsDomain B] [IsDedekindDomain B]
    [Algebra A B] [Algebra B L] [IsScalarTower A B L]
    [IsIntegralClosure B A L]
    (𝔭 : HeightOneSpectrum A)
    (𝔮 : HeightOneSpectrum B)
    (h𝔮_over_𝔭 : 𝔭.asIdeal ≤ Ideal.comap (algebraMap A B) 𝔮.asIdeal)
    [IsFractionRing B L]
    [𝔮.asIdeal.LiesOver 𝔭.asIdeal]
    (hgal : IsGalois K L) :
    letI instAlg : Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L) := by
      exact instAlgebraAdicCompletionOfLiesOver (L := L) K 𝔭 𝔮 h𝔮_over_𝔭
    IsGalois (𝔭.adicCompletion K) (𝔮.adicCompletion L) ∧
    ∃ (φ : (𝔮.adicCompletion L ≃ₐ[𝔭.adicCompletion K] 𝔮.adicCompletion L) →*
          (L ≃ₐ[K] L)),
      Function.Injective φ := by
  letI inst_alg : Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L) := by
      exact instAlgebraAdicCompletionOfLiesOver (L := L) K 𝔭 𝔮 h𝔮_over_𝔭


  have hIsGalois : IsGalois (𝔭.adicCompletion K) (𝔮.adicCompletion L) := by


    exact isGalois_adicCompletion A K L B 𝔭 𝔮 h𝔮_over_𝔭 hgal


  have hInj : ∃ (φ : (𝔮.adicCompletion L ≃ₐ[𝔭.adicCompletion K]
        𝔮.adicCompletion L) →* (L ≃ₐ[K] L)),
      Function.Injective φ := by

    haveI h_sc : IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L) :=
      isScalarTower_adicCompletion (L := L) K 𝔭 𝔮 h𝔮_over_𝔭
    haveI h_sc2 : IsScalarTower K L (𝔮.adicCompletion L) := inferInstance
    have h_gen : Algebra.adjoin (𝔭.adicCompletion K)
        (Set.range (algebraMap L (𝔮.adicCompletion L))) = ⊤ := by
      exact adjoin_range_algebraMap_adicCompletion_eq_top A K L B 𝔭 𝔮 h𝔮_over_𝔭
    haveI : Normal K L := IsGalois.to_normal

    refine ⟨(AlgEquiv.restrictNormalHom (F := K) (K₁ := 𝔮.adicCompletion L) L).comp
      ⟨⟨fun σ => AlgEquiv.restrictScalars K σ, rfl⟩, fun _ _ => rfl⟩, ?_⟩

    intro σ τ hστ
    simp only [MonoidHom.comp_apply, OneHom.coe_mk] at hστ

    have h_eq : ∀ y : L, σ (algebraMap L (𝔮.adicCompletion L) y) =
        τ (algebraMap L (𝔮.adicCompletion L) y) := by
      intro y
      have h1 := AlgEquiv.restrictNormal_commutes (σ.restrictScalars K) L y
      have h2 := AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) L y
      rw [AlgEquiv.restrictScalars_apply] at h1 h2
      rw [← h1, ← h2]
      congr 1
      exact AlgEquiv.ext_iff.mp hστ y

    apply AlgEquiv.ext
    intro x
    have h_alg : ∀ y ∈ Set.range (algebraMap L (𝔮.adicCompletion L)),
        (σ.toAlgHom : 𝔮.adicCompletion L →ₐ[𝔭.adicCompletion K] 𝔮.adicCompletion L) y =
        (τ.toAlgHom : 𝔮.adicCompletion L →ₐ[𝔭.adicCompletion K] 𝔮.adicCompletion L) y := by
      rintro _ ⟨y, rfl⟩
      exact h_eq y
    exact AlgHom.ext_iff.mp (AlgHom.ext_of_adjoin_eq_top h_gen h_alg) x
  exact ⟨hIsGalois, hInj⟩

universe u_A u_K u_L u_B in

open IsDedekindDomain in
theorem theorem_11_23_part1_separable
    (A : Type*) [CommRing A] [IsDedekindDomain A] [IsDomain A]
    (K : Type*) [Field K] [CharZero K] [Algebra A K] [IsFractionRing A K]
    (L : Type*) [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (B : Type*) [CommRing B] [IsDomain B] [IsDedekindDomain B]
    [Algebra A B] [Algebra B L] [IsScalarTower A B L]
    [IsIntegralClosure B A L] [IsFractionRing B L]
    (𝔭 : IsDedekindDomain.HeightOneSpectrum A)
    (𝔮 : IsDedekindDomain.HeightOneSpectrum B)
    (h𝔮_over_𝔭 : 𝔭.asIdeal ≤ Ideal.comap (algebraMap A B) 𝔮.asIdeal)
    [Algebra (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [IsScalarTower K (𝔭.adicCompletion K) (𝔮.adicCompletion L)]
    [IsScalarTower K L (𝔮.adicCompletion L)]
    [FiniteDimensional (𝔭.adicCompletion K) (𝔮.adicCompletion L)] :
    Algebra.IsSeparable (𝔭.adicCompletion K) (𝔮.adicCompletion L) := by


  haveI : CharZero (𝔭.adicCompletion K) :=
    charZero_of_injective_algebraMap
      (FaithfulSMul.algebraMap_injective K (𝔭.adicCompletion K))

  haveI : Algebra.IsAlgebraic (𝔭.adicCompletion K) (𝔮.adicCompletion L) :=
    Algebra.IsAlgebraic.of_finite (𝔭.adicCompletion K) (𝔮.adicCompletion L)


  exact ⟨fun x => (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)).separable⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
open IsDedekindDomain in
theorem theorem_11_23_part2_unique_prime
    (A : Type*) [CommRing A] [IsDedekindDomain A] [IsDomain A]
    (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (L : Type*) [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (B : Type*) [CommRing B] [IsDomain B] [IsDedekindDomain B]
    [Algebra A B] [Algebra B L] [IsScalarTower A B L]
    [IsIntegralClosure B A L] [IsFractionRing B L]
    (𝔭 : IsDedekindDomain.HeightOneSpectrum A)
    (𝔮 : IsDedekindDomain.HeightOneSpectrum B)
    (h𝔮_over_𝔭 : 𝔭.asIdeal ≤ Ideal.comap (algebraMap A B) 𝔮.asIdeal) :
    IsDiscreteValuationRing (𝔮.adicCompletionIntegers L) := inferInstance

end
end KroneckerWeber
end
