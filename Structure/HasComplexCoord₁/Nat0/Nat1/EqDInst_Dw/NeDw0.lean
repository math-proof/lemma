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
public import Structure.v1.Atlas.GeometryOfManifolds.code.LefschetzPencils
public import Class.ThurstonSplittingData.FunctionNat.Type.DifferentialFormSpace.FunctionNat.Type.DifferentialFormSpace.FunctionNat.Type.DifferentialFormSpace.SymplecticFibration.SymplecticManifold.Nat2.EqPullbackFiberInclusion
public import Structure.HasComplexCoords₂.Nat0.Nat0.Nat1.Nat1.EqDInst_Dz₁.EqDInst_Dz₂.NeDz₁0.All_NeDz₂SMul_Dz₁
@[expose] public section
open DifferentialFormSpace


/-- A single local complex coordinate $w$ with non-zero differential $dw$, used as the
target coordinate for the standard Lefschetz model $w = z_1^2 + z_2^2$. -/
structure HasComplexCoord₁
    (Ω : ℕ → Type*) (VF : Type*)
    [inst : DifferentialFormSpace Ω VF] where
  w : Ω 0
  dw : Ω 1
  dw_eq : inst.d w = dw
  dw_ne_zero : dw ≠ 0
