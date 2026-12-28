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
@[expose] public section
open DifferentialFormSpace


/-- Local complex coordinates $(z_1, z_2)$ on a 2-complex-dimensional patch:
two 0-forms $z_1, z_2$ with their differentials $dz_1, dz_2$, where $dz_1 \neq 0$
and $dz_2$ is not a real multiple of $dz_1$ (so $\{dz_1, dz_2\}$ are linearly
independent). Used to express the Lefschetz local model $(z_1, z_2) \mapsto z_1^2 + z_2^2$. -/
structure HasComplexCoords₂
    (Ω : ℕ → Type*) (VF : Type*)
    [inst : DifferentialFormSpace Ω VF] where
  z₁ : Ω 0
  z₂ : Ω 0
  dz₁ : Ω 1
  dz₂ : Ω 1
  dz₁_eq : inst.d z₁ = dz₁
  dz₂_eq : inst.d z₂ = dz₂
  dz₁_ne_zero : dz₁ ≠ 0
  dz₂_indep : ∀ (r : ℝ), dz₂ ≠ r • dz₁
