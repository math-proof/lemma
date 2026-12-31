/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/CategoryOII.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.LieGroups.code.CategoryO.Part3
public import Theorem.Int.IsInQPlus0
public import Lemma.Int.SurjectiveFun_Comp.Surjective
public import Def.v1.Atlas.LieGroups.code.TensorHomAxiom
public import Theorem.v1.Atlas.LieGroups.code.CategoryOII


public noncomputable section

open Classical

universe uCatO

universe u_V u_M u_P

variable (R : Type*) [CommRing R]

variable (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra R 𝔤]

variable {R 𝔤}

structure LieModule.CompositionSeriesOf
    {Δ : TriangularDecomposition R 𝔤}
    (_rd : TriangularDecomposition.PositiveRootData Δ)
    (M : Type*) [AddCommGroup M] [Module R M]
    [LieRingModule 𝔤 M] [LieModule R 𝔤 M] where
  length : ℕ
  series : Fin (length + 1) → LieSubmodule R 𝔤 M
  bot : series ⟨0, Nat.zero_lt_succ length⟩ = ⊥
  top : series ⟨length, Nat.lt_succ_iff.mpr le_rfl⟩ = ⊤
  strictly_increasing : ∀ i : Fin length, series i.castSucc < series i.succ
  quotients_irreducible : ∀ i : Fin length,
    LieModule.IsIrreducible R 𝔤
      (↥(series i.succ) ⧸ (series i.castSucc).comap (series i.succ).incl)

end
