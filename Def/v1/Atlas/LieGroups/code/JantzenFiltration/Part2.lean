module
public import Def.v1.Atlas.LieGroups.code.VermaModules.Part7
public import Lemma.Int.WeightSubspace.eq.ToSubmoduleWeightSpace
public import Theorem.Int.Any_All_Eq.of.LeKer_Ker.Surjective
public import Structure.v1.Atlas.LieGroups.code.HarishChandraIsomorphism.Part2
public import Def.v1.Atlas.LieGroups.code.JantzenFiltration
public import Structure.FormalCharacterData.Type.AddCommGroupCharGroup.FunctionLieSubmodule.FunctionFunction𝔥.EqChSub_ChVermaWt.EqChSub_0


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/JantzenFiltration.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
section JantzenFiltrationProps
open TriangularDecomposition

variable {R : Type*} [CommRing R]

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]

variable {Δ : TriangularDecomposition R 𝔤}

attribute [instance] FormalCharacterData.instACG

noncomputable def jantzenSumRoots {rd : PositiveRootData Δ}
    (wg : WeylGroupData Δ)
    (cd : RootCorootData rd)
    (lam : Δ.𝔥 →ₗ[R] R) : Finset (Δ.𝔥 →ₗ[R] R) := by
  classical
  exact rd.posRoots.filter (fun α =>
    ∃ n : ℕ, 0 < n ∧ cd.corootPairing (lam + wg.ρ) α = (n : R))

end JantzenFiltrationProps
