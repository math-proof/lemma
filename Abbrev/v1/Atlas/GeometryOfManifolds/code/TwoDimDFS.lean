/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/TwoDimDFS.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.GeometryOfManifolds.code.DifferentialForms.Part2
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.DifferentialForms
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS
set_option autoImplicit false
set_option maxHeartbeats 800000


@[expose] public noncomputable section

/-- Real polynomials in two variables $\mathbb{R}[x_0, x_1]$, used as the function ring
underlying the polynomial DFS on $\mathbb{R}^2$. -/
abbrev Poly2 := MvPolynomial (Fin 2) ℝ

end
