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
@[expose] public section
open DifferentialFormSpace


/-- The **monodromy representation** of a Lefschetz fibration: for each singular fiber,
a Dehn twist of the generic fiber, together with its inverse, satisfying the
two-sided inverse axioms. -/
structure MonodromyRep
    {Ω_F : ℕ → Type*} {VF_F : Type*}
    [inst_F : DifferentialFormSpace Ω_F VF_F] where
  numSingularFibers : ℕ
  dehnTwist : Fin numSingularFibers → DFSMorphism Ω_F VF_F Ω_F VF_F
  dehnTwistInv : Fin numSingularFibers → DFSMorphism Ω_F VF_F Ω_F VF_F
  left_inv : ∀ (j : Fin numSingularFibers) {p : ℕ} (α : Ω_F p),
    (dehnTwistInv j).pullback ((dehnTwist j).pullback α) = α
  right_inv : ∀ (j : Fin numSingularFibers) {p : ℕ} (α : Ω_F p),
    (dehnTwist j).pullback ((dehnTwistInv j).pullback α) = α
