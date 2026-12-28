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
public import Structure.HasComplexCoord₁.Nat0.Nat1.EqDInst_Dw.NeDw0
@[expose] public section
open DifferentialFormSpace


/-- The local model map $q: \mathbb{C}^2 \to \mathbb{C}$ at a Lefschetz critical point,
characterized in coordinates by the formula $q^*(w) = z_1^2 + z_2^2$. -/
structure IsStandardQuadraticMap
    {Ω_src : ℕ → Type*} {VF_src : Type*}
    {Ω_tgt : ℕ → Type*} {VF_tgt : Type*}
    [inst_src : DifferentialFormSpace Ω_src VF_src]
    [inst_tgt : DifferentialFormSpace Ω_tgt VF_tgt]
    (q : DFSMorphism Ω_src VF_src Ω_tgt VF_tgt)
    (coords_src : HasComplexCoords₂ Ω_src VF_src)
    (coord_tgt : HasComplexCoord₁ Ω_tgt VF_tgt) where
  q_formula : q.pullback coord_tgt.w =
    inst_src.fMul coords_src.z₁ coords_src.z₁ +
    inst_src.fMul coords_src.z₂ coords_src.z₂
