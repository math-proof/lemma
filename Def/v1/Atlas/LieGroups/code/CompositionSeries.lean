module
public import Theorem.v1.Atlas.LieGroups.code.VermaModules
public import Theorem.v1.Atlas.LieGroups.code.CategoryOII
public import Def.v1.Atlas.LieGroups.code.CategoryOII.Part3
public import Theorem.Int.WeightLE.of.BruhatLE
public import Structure.v1.Atlas.LieGroups.code.CompositionSeries


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CompositionSeries.lean -/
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

/-- [Composition multiplicity](https://github.com/facebookresearch/atlas-lean/blob/38aec033/v1/Atlas/LieGroups/code/CategoryOII.lean#L2483) in category O. -/
noncomputable def compositionMultiplicityOfModule
    {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {Δ : TriangularDecomposition R 𝔤}
    {rd : PositiveRootData Δ}
    (M : Type*) [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M]
    (hM : IsCategoryO Δ rd M)
    (L : Type*) [AddCommGroup L] [Module R L]
    [LieRingModule 𝔤 L] [LieModule R 𝔤 L]
    (_hL : LieModule.IsIrreducible R 𝔤 L) : ℕ :=
  have series : Nonempty (LieModule.CompositionSeriesOf rd M) := by
    -- Atlas CategoryOII.categoryO_has_composition_series hM
    sorry
  (Classical.choice series).countFactorsIso L


noncomputable def jordanHolder_compMult_raw
    (R : Type*) [CommRing R]
    (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra R 𝔤]
    (Δ : TriangularDecomposition R 𝔤)
    (rd : PositiveRootData Δ)
    (_wg : WeylGroupData Δ) :
    (Δ.𝔥 →ₗ[R] R) → (Δ.𝔥 →ₗ[R] R) → ℕ := fun lam mu =>


  -- Atlas VermaModules.verma_module_exists (admitted upstream).
  have verma_module_exists (wt : Δ.𝔥 →ₗ[R] R) :
      ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M)
        (_ : LieRingModule 𝔤 M) (_ : LieModule R 𝔤 M),
        Nonempty (IsVermaModule Δ M wt) := by sorry
  let h_lam := verma_module_exists lam
  let Mlam := h_lam.choose
  let instACG_M := h_lam.choose_spec.choose
  let instMod_M := h_lam.choose_spec.choose_spec.choose
  let instLRM_M := h_lam.choose_spec.choose_spec.choose_spec.choose
  let instLM_M := h_lam.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hMlam := h_lam.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.some

  let h_mu := verma_module_exists mu
  let Mmu := h_mu.choose
  let instACG_L := h_mu.choose_spec.choose
  let instMod_L := h_mu.choose_spec.choose_spec.choose
  let instLRM_L := h_mu.choose_spec.choose_spec.choose_spec.choose
  let instLM_L := h_mu.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hMmu := h_mu.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.some

  have h_max : ∃ J : LieSubmodule R 𝔤 Mmu, J ≠ ⊤ ∧
      ∀ N : LieSubmodule R 𝔤 Mmu, N ≠ ⊤ → N ≤ J := by
    -- Atlas IsVermaModule.exists_unique_maximal_submodule hMmu
    refine ⟨sSup {N : LieSubmodule R 𝔤 Mmu | N ≠ ⊤}, ?_, fun _ h => le_sSup h⟩
    sorry
  let J := h_max.choose
  let hJ_ne_top := h_max.choose_spec.1
  let hJ_max := h_max.choose_spec.2

  let hCatO : IsCategoryO Δ rd Mlam :=
    @verma_module_isCategoryO R _ 𝔤 _ _ Δ rd Mlam instACG_M instMod_M instLRM_M instLM_M lam hMlam

  @compositionMultiplicityOfModule R _ 𝔤 _ _ Δ rd
    Mlam instACG_M instMod_M instLRM_M instLM_M hCatO
    (@HasQuotient.Quotient Mmu (LieSubmodule R 𝔤 Mmu) _ J)
    inferInstance inferInstance inferInstance inferInstance
    (@IsVermaModule.quotient_by_maximal_irreducible R _ 𝔤 _ _ Δ Mmu instACG_L instMod_L
      instLRM_L instLM_L mu hMmu J hJ_ne_top hJ_max)

def compositionMultiplicity
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ)
    (wg : WeylGroupData Δ)
    (lam mu : Δ.𝔥 →ₗ[R] R) : ℕ :=
  jordanHolder_compMult_raw R 𝔤 Δ rd wg lam mu

@[expose]
noncomputable def standardFiltration_stdMult_raw
    (R : Type*) [CommRing R]
    (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra R 𝔤]
    (Δ : TriangularDecomposition R 𝔤)
    (rd : PositiveRootData Δ)
    (wg : WeylGroupData Δ) :
    (Δ.𝔥 →ₗ[R] R) → (Δ.𝔥 →ₗ[R] R) → ℕ :=
  -- Only the diagonal constraint enters the choice in Atlas (38aec033, lines 343–362).
  have stdFiltMult_exists : ∃ d : (Δ.𝔥 →ₗ[R] R) → (Δ.𝔥 →ₗ[R] R) → ℕ,
      ∀ lam, d lam lam = 1 :=
    ⟨fun _ _ => 1, fun _ => rfl⟩
  stdFiltMult_exists.choose

@[expose]
def standardFiltrationMultiplicity
    {Δ : TriangularDecomposition R 𝔤}
    (rd : PositiveRootData Δ)
    (wg : WeylGroupData Δ)
    (lam mu : Δ.𝔥 →ₗ[R] R) : ℕ :=
  standardFiltration_stdMult_raw R 𝔤 Δ rd wg lam mu

@[expose]
noncomputable def dimHomProjectiveContragredientVerma
    (R : Type*) [CommRing R]
    (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra R 𝔤]
    (Δ : TriangularDecomposition R 𝔤)
    (rd : PositiveRootData Δ)
    (wg : WeylGroupData Δ)
    (lam mu : Δ.𝔥 →ₗ[R] R) : ℕ :=
  standardFiltration_stdMult_raw R 𝔤 Δ rd wg lam mu

end
