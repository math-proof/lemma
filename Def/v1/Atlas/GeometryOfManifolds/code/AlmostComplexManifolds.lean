/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticManifolds
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.CompatibleComplexStructures
public import Theorem.v1.Atlas.GeometryOfManifolds.code.CompatibleComplexStructures
public import Class.v1.Atlas.GeometryOfManifolds.code.TangentBundleDFS
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Structure.v1.Atlas.GeometryOfManifolds.code.AlmostComplexManifolds
public import Class.IsContractible.Type

@[expose] public section

set_option autoImplicit false

open DifferentialFormSpace SymplecticLinearAlgebra


namespace IsContractible

variable {S : Type*} [hc : IsContractible S]

/-- The retraction at time $t \in [0, 1]$: the convex combination
$(1 - t)\,\mathrm{embed}(s) + t\,\mathrm{embed}(\star)$ pulled back via `normalize`. -/
noncomputable def retraction (t : Set.Icc (0 : ℝ) 1) (s : S) : S :=
  letI := hc.ambientAddCommGroup
  letI := hc.ambientModule
  hc.normalize ((1 - t.val) • hc.embed s + t.val • hc.embed hc.point)

end IsContractible
