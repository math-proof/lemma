module
public import Def.v1.Atlas.LieGroups.code.CompositionSeries
public import Lemma.Int.StandardFiltrationMultiplicity.eq.DimHomProjectiveContragredientVerma
public import Def.v1.Atlas.LieGroups.code.DualityFunctorDefs
public import Theorem.v1.Atlas.LieGroups.code.BGGReciprocity.Part2


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/BGGReciprocity.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

universe uCatO
open TriangularDecomposition

variable (R : Type*) [CommRing R]

variable (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra R 𝔤]

variable {R 𝔤}

noncomputable def lieModuleHomToUEALinearMap_local
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {M N : Type uCatO} [AddCommGroup M] [Module R M] [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    [AddCommGroup N] [Module R N] [LieRingModule 𝔤 N] [LieModule R 𝔤 N]
    (f : M →ₗ⁅R, 𝔤⁆ N) :
    letI := instModuleUEASubalg Δ.𝔫_neg M
    letI := instModuleUEASubalg Δ.𝔫_neg N
    M →ₗ[UniversalEnvelopingAlgebra R ↥Δ.𝔫_neg] N := by
  letI := instModuleUEASubalg Δ.𝔫_neg M
  letI := instModuleUEASubalg Δ.𝔫_neg N
  exact {
    toFun := f
    map_add' := f.toLinearMap.map_add
    map_smul' := fun r m => lieModuleHom_ueaSubalg_compat_local f r m
  }

def IsFreeOverNMinus
    {Δ : TriangularDecomposition R 𝔤}
    (X : Type*) [AddCommGroup X] [Module R X]
    [LieRingModule 𝔤 X] [LieModule R 𝔤 X] : Prop :=
  letI := instModuleUEASubalg Δ.𝔫_neg X
  Module.Free (UniversalEnvelopingAlgebra R Δ.𝔫_neg) X

-- Restored from Atlas 38aec033, CompositionSeries.lean.
@[expose]
noncomputable def projectiveCoverCompMult_raw
    (R : Type*) [CommRing R]
    (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra R 𝔤]
    (Δ : TriangularDecomposition R 𝔤)
    (rd : PositiveRootData Δ)
    (wg : WeylGroupData Δ) :
    (Δ.𝔥 →ₗ[R] R) → (Δ.𝔥 →ₗ[R] R) → ℕ := fun lam mu =>

  -- Atlas leaves this finite-support proof open.
  have hSupport : ∃ S : Finset (Δ.𝔥 →ₗ[R] R),
      lam ∈ S ∧
      ∀ nu, nu ∉ S → jordanHolder_compMult_raw R 𝔤 Δ rd wg nu lam = 0 := by sorry
  let S := hSupport.choose
  S.sum fun nu =>
    jordanHolder_compMult_raw R 𝔤 Δ rd wg nu lam *
    jordanHolder_compMult_raw R 𝔤 Δ rd wg nu mu

@[expose]
def cartanMultiplicity
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ)
    (wg : WeylGroupData Δ)
    (lam mu : Δ.𝔥 →ₗ[R] R) : ℕ :=
  projectiveCoverCompMult_raw R 𝔤 Δ rd wg lam mu

@[expose]
def cartanMatrixEntry
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ)
    (wg : WeylGroupData Δ)
    (lam mu : Δ.𝔥 →ₗ[R] R) : ℕ :=
  cartanMultiplicity rd wg lam mu

end
