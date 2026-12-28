/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/LefschetzPencils.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Class.HasSymplecticHypersurface.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.AdvancedKahler
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.HodgeTheory
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part12
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.LefschetzPencils
public import Class.IsOriented.FunctionNat.Type.DifferentialFormSpace
public import Structure.LefschetzFibration.DFSMorphism_VF_M_VF_B2.DFSMorphism_VF_F_VF_M.Nat.EqDimOrientM4.EqDimOrientB2.All_HasLocalQuadraticModel
@[expose] public section
open DifferentialFormSpace


/-- A **vanishing cycle** of a Lefschetz fibration: a (codimension-one) cycle in a
generic fiber that collapses to a point at a designated critical point, encoded as
a morphism from a "cycle" form space into the fiber form space along with the
critical-point index. -/
structure VanishingCycle
    {Ω_F : ℕ → Type*} {VF_F : Type*}
    {Ω_S : ℕ → Type*} {VF_S : Type*}
    [inst_F : DifferentialFormSpace Ω_F VF_F]
    [inst_S : DifferentialFormSpace Ω_S VF_S] where
  cycle : DFSMorphism Ω_S VF_S Ω_F VF_F
  criticalPointIndex : ℕ
