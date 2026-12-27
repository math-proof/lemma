/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticSum.lean -/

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


/-- Data describing a symplectic sum (Definition 3): the differential-form structure
on the connected sum of two symplectic manifolds glued along a codimension-2
symplectic submanifold, here aliased to the underlying `FiberSum.DFS` structure. -/
abbrev SymplecticSumData := @FiberSum.DFS

