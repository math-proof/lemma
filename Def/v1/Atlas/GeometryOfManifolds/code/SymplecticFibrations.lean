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
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds.Part3
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part12
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Structure.v1.Atlas.GeometryOfManifolds.code.LefschetzPencils.Part6
public import Class.BranchedCoverPerturbationData.FunctionNat.Type.DifferentialFormSpace.Nat2.Nat2.Real
public import Structure.HasAdjunctionData.Nat.Int.Int.Int.Int.EqChern_tangentSub2Mul_Genus.EqChern_normalSelfIntersection.EqC₁_evalAddChern_tangentChern_normal
public import Structure.RamificationData.FunctionNat.Type.DifferentialFormSpace_VF_R.FunctionNat.Type.DifferentialFormSpace_VF_D.DFSMorphism_VF_R_VF_XInst_RInst_X.DFSMorphism_VF_D_VF_YInst_DInst_Y.DFSMorphism_VF_R_VF_DInst_RInst_D.NotInjectiveFun_ΙInst_R_PullbackInclRPullbackF_ΩTargetBc.All_EqPullbackS_Pullback
public import Structure.ManifoldSymplecticForm.Nat.Function_Function_Real.All_Eq_NegForm.InjectiveForm
public import Structure.FiberSum.Function.Function.Injective.Injective.MDifferentiable.MDifferentiable.ManifoldSymplecticForm.ManifoldSymplecticForm.ManifoldSymplecticForm.EqAddHalfDimSympQ1HalfDimSymp₁.EqAddHalfDimSympQ1HalfDimSymp₂.Any_AndBijective_All_Any_Eq.Any_AndBijective_All_Any_Eq
public import Structure.LefschetzPencil.Mfld.Function.Nat.FunctionFinNumCriticalPoints.All_FunctionAll_Ne_CriticalPoints_MDifferentiableAt.All_EqMfderiv.All_FunctionAll_Ne_CriticalPoints_SurjectiveMfderiv.Any_And_NonemptyPreimage_Brace
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.LefschetzPencils

@[expose] public section

set_option autoImplicit false

open DifferentialFormSpace


/-- Definition 1: a map $f : M \to B$ is a symplectic fibration with fiber $(F, \omega_F)$ if there exists a `SymplecticFibration` structure realizing $f$, the fiber inclusion, and the fiber symplectic form (so the structure group reduces to $\mathrm{Symp}(F, \omega_F)$). -/
def IsSymplecticFibration
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    {Ω_B : ℕ → Type*} {VF_B : Type*}
    {Ω_F : ℕ → Type*} {VF_F : Type*}
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    [inst_B : DifferentialFormSpace Ω_B VF_B]
    [inst_F : DifferentialFormSpace Ω_F VF_F]
    (f : DFSMorphism Ω_M VF_M Ω_B VF_B)
    (fiberInclusion : DFSMorphism Ω_F VF_F Ω_M VF_M)
    (fiberSymplectic : SymplecticManifold Ω_F VF_F) : Prop :=
  ∃ (fib : SymplecticFibration (inst_M := inst_M) (inst_B := inst_B) (inst_F := inst_F)),
    fib.f = f ∧
    fib.fiberInclusion = fiberInclusion ∧
    fib.fiberSymplectic = fiberSymplectic


/-- A map $f : M \to B^2$ is a Lefschetz fibration (with generic fiber inclusion) if it is realized by some `LefschetzFibration` structure. -/
def IsLefschetzFibration
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    {Ω_B2 : ℕ → Type*} {VF_B2 : Type*}
    {Ω_F : ℕ → Type*} {VF_F : Type*}
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    [inst_B2 : DifferentialFormSpace Ω_B2 VF_B2]
    [inst_F : DifferentialFormSpace Ω_F VF_F]
    [IsOriented Ω_M VF_M] [IsOriented Ω_B2 VF_B2]
    (f : DFSMorphism Ω_M VF_M Ω_B2 VF_B2)
    (genericFiberInclusion : DFSMorphism Ω_F VF_F Ω_M VF_M) : Prop :=
  ∃ (lf : LefschetzFibration (inst_M := inst_M) (inst_B2 := inst_B2) (inst_F := inst_F)),
    lf.f = f ∧
    lf.genericFiberInclusion = genericFiberInclusion


