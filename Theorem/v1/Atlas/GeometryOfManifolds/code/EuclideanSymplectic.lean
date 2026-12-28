module
public import Def.v1.Atlas.GeometryOfManifolds.code.EuclideanDFS.Part3
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.EuclideanDFS
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/EuclideanSymplectic.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

open EuclideanΩ

/-- Every element of `Fin 2` is either `0` or `1`. -/
lemma Fin2_eq_zero_or_one (k : Fin 2) : k = 0 ∨ k = 1 := by
  rcases k with ⟨k, hk⟩; simp only [Fin.ext_iff]; omega

end
