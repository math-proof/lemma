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
public import Theorem.v1.Atlas.GeometryOfManifolds.code.AlmostComplexManifolds.Part2
set_option autoImplicit false
open DifferentialFormSpace SymplecticLinearAlgebra


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

section Contractibility_Mathlib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Fiberwise contractibility in Mathlib formalism: at each $x \in M$, the space of linear
complex structures compatible with $\omega_x$ is contractible. -/
@[reducible]
noncomputable def fiberwise_acs_contractible_Mathlib
    [hfd : FiniteDimensional ℝ E]
    (ω : PointwiseSymplecticForm I M) (x : M) :
    letI : FiniteDimensional ℝ (TangentSpace I x) := hfd
    IsContractible (CompatibleComplexStructureSpace (ω.form x)) := by
  letI : FiniteDimensional ℝ (TangentSpace I x) := hfd
  exact fiberwise_acs_contractible (pointwise_form_is_symplectic ω x)

end Contractibility_Mathlib
