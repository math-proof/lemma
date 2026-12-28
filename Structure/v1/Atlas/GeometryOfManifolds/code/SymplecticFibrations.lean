/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticFibrations.lean -/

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
public import Structure.FiberSum.DFS.SymplecticManifold_VF₁.SymplecticManifold_VF₂.SymplecticManifold_VF_Q.DFSMorphism_VF_Q_VF₁.DFSMorphism_VF_Q_VF₂.EqPullback_ΩΩ.EqPullback_ΩΩ.EqAddNDim_Q1NDim_M₁.EqAddNDim_Q1NDim_M₂.Any_AndEqDInst₁_0AndEqPullback.Any_AndEqDInst₂_0AndEqPullback
public import Class.IsFinitelyPresented.Type.Group
public import Class.IsFundGroupOfSymplectic4Mfd.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.Type.Group
public import Structure.HasHandlebodyDecomposition.Any_AndEq_1And_Lt0
public import Structure.HasEulerCharacteristic.Int
public import Class.IsOmegaTame.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.DFSMorphism
public import Structure.SymplecticBranchedCovering.SymplecticManifold_VF_Y.DFSMorphism_VF_X_VF_Y.Nat.Lt0Degree
public import Class.BranchedCoverPerturbationData.FunctionNat.Type.DifferentialFormSpace.Nat2.Nat2.Real
public import Structure.HasAdjunctionData.Nat.Int.Int.Int.Int.EqChern_tangentSub2Mul_Genus.EqChern_normalSelfIntersection.EqC₁_evalAddChern_tangentChern_normal
public import Structure.RamificationData.FunctionNat.Type.DifferentialFormSpace_VF_R.FunctionNat.Type.DifferentialFormSpace_VF_D.DFSMorphism_VF_R_VF_XInst_RInst_X.DFSMorphism_VF_D_VF_YInst_DInst_Y.DFSMorphism_VF_R_VF_DInst_RInst_D.NotInjectiveFun_ΙInst_R_PullbackInclRPullbackF_ΩTargetBc.All_EqPullbackS_Pullback
public import Structure.ManifoldSymplecticForm.Nat.Function_Function_Real.All_Eq_NegForm.InjectiveForm
public import Structure.FiberSum.Function.Function.Injective.Injective.MDifferentiable.MDifferentiable.ManifoldSymplecticForm.ManifoldSymplecticForm.ManifoldSymplecticForm.EqAddHalfDimSympQ1HalfDimSymp₁.EqAddHalfDimSympQ1HalfDimSymp₂.Any_AndBijective_All_Any_Eq.Any_AndBijective_All_Any_Eq
public import Structure.LefschetzPencil.Mfld.Function.Nat.FunctionFinNumCriticalPoints.All_FunctionAll_Ne_CriticalPoints_MDifferentiableAt.All_EqMfderiv.All_FunctionAll_Ne_CriticalPoints_SurjectiveMfderiv.Any_And_NonemptyPreimage_Brace
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.LefschetzPencils
public import Def.v1.Atlas.GeometryOfManifolds.code.SymplecticFibrations
public section

set_option autoImplicit false

open DifferentialFormSpace


/-- Data for local trivializations of a symplectic fibration: local fiber projections $p_i : M \supset U_i \to F$ that are compatible with transition functions, plus primitives $\beta_i$ realizing $p_i^*\omega_F - \eta = d\beta_i$ for a global $2$-form $\eta$ (used in Thurston's construction). -/
structure SymplecticFibration.LocalTrivializationData
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    {Ω_B : ℕ → Type*} {VF_B : Type*}
    {Ω_F : ℕ → Type*} {VF_F : Type*}
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    [inst_B : DifferentialFormSpace Ω_B VF_B]
    [inst_F : DifferentialFormSpace Ω_F VF_F]
    (fib : SymplecticFibration (inst_M := inst_M) (inst_B := inst_B) (inst_F := inst_F)) where
  localProj : fib.CoverIdx → DFSMorphism Ω_M VF_M Ω_F VF_F
  proj_transition_compat : ∀ (i j : fib.CoverIdx) {p : ℕ} (α : Ω_F p),
    (localProj i).pullback ((fib.transitionMap i j).pullback α) =
    (localProj j).pullback α
  localPrimitive : fib.CoverIdx → Ω_M 1
  proj_pullback_eq : ∀ (i : fib.CoverIdx) (η : Ω_M 2),
    (localProj i).pullback fib.fiberSymplectic.ω =
      η + inst_M.d (localPrimitive i)

