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
public import Structure.VanishingCycle.DFSMorphism_VF_S_VF_F.Nat
public import Structure.MonodromyRep.Nat.FunctionFinNumSingularFibersDFSMorphism_VF_F.FunctionFinNumSingularFibersDFSMorphism_VF_F.All_EqPullbackDehnTwistInv_PullbackDehnTwist.All_EqPullbackDehnTwist_PullbackDehnTwistInv
public import Structure.FiberClassNonzero.Any_AndEqDInst_M_0NePullbackGenericFiberInclusionLf
public import Class.IsBlowup.FunctionNat.Type.FunctionNat.Type.DifferentialFormSpace.DifferentialFormSpace.SymplecticManifold
public import Class.AdmitsLefschetzFibration.FunctionNat.Type.DifferentialFormSpace
@[expose] public section
open DifferentialFormSpace


/-- **Donaldson's theorem on Lefschetz pencils.**

For any compact symplectic 4-manifold $(M^4, \omega)$, after blowing up finitely many
points the resulting manifold $\hat M$ admits a Lefschetz fibration to $S^2$. -/
structure FiberSum.DFS
    {Ω₁ : ℕ → Type*} {VF₁ : Type*}
    {Ω₂ : ℕ → Type*} {VF₂ : Type*}
    {Ω_Q : ℕ → Type*} {VF_Q : Type*}
    [inst₁ : DifferentialFormSpace Ω₁ VF₁]
    [inst₂ : DifferentialFormSpace Ω₂ VF₂]
    [inst_Q : DifferentialFormSpace Ω_Q VF_Q]
    [dim_M₁ : SymplecticManifoldDim Ω₁ VF₁]
    [dim_M₂ : SymplecticManifoldDim Ω₂ VF₂]
    [dim_Q : SymplecticManifoldDim Ω_Q VF_Q]
    [IsCompactManifold Ω_Q VF_Q] where
  M₁ : SymplecticManifold Ω₁ VF₁
  M₂ : SymplecticManifold Ω₂ VF₂
  Q : SymplecticManifold Ω_Q VF_Q
  ι₁ : DFSMorphism Ω_Q VF_Q Ω₁ VF₁
  ι₂ : DFSMorphism Ω_Q VF_Q Ω₂ VF₂
  ι₁_symplectic : ι₁.pullback M₁.ω = Q.ω
  ι₂_symplectic : ι₂.pullback M₂.ω = Q.ω
  codim_two_M₁ : dim_Q.n + 1 = dim_M₁.n
  codim_two_M₂ : dim_Q.n + 1 = dim_M₂.n
  normalBundleTriv_M₁ : ∃ (η : Ω₁ 2),
    inst₁.d η = 0 ∧ ι₁.pullback η = 0 ∧ η ≠ 0
  normalBundleTriv_M₂ : ∃ (η : Ω₂ 2),
    inst₂.d η = 0 ∧ ι₂.pullback η = 0 ∧ η ≠ 0
