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
public import Structure.FiberSum.DFS.SymplecticManifold_VF₁.SymplecticManifold_VF₂.SymplecticManifold_VF_Q.DFSMorphism_VF_Q_VF₁.DFSMorphism_VF_Q_VF₂.EqPullback_ΩΩ.EqPullback_ΩΩ.EqAddNDim_Q1NDim_M₁.EqAddNDim_Q1NDim_M₂.Any_AndEqDInst₁_0AndEqPullback.Any_AndEqDInst₂_0AndEqPullback
public import Class.IsFinitelyPresented.Type.Group
public import Class.IsFundGroupOfSymplectic4Mfd.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.Type.Group
public import Structure.HasHandlebodyDecomposition.Any_AndEq_1And_Lt0
public import Structure.HasEulerCharacteristic.Int
public import Class.IsOmegaTame.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.DFSMorphism
public import Structure.SymplecticBranchedCovering.SymplecticManifold_VF_Y.DFSMorphism_VF_X_VF_Y.Nat.Lt0Degree
public import Class.BranchedCoverPerturbationData.FunctionNat.Type.DifferentialFormSpace.Nat2.Nat2.Real
public import Structure.HasAdjunctionData.Nat.Int.Int.Int.Int.EqChern_tangentSub2Mul_Genus.EqChern_normalSelfIntersection.EqC₁_evalAddChern_tangentChern_normal
@[expose] public section
open DifferentialFormSpace


/-- Data for the **ramification locus** $R \subset X$ of a symplectic branched cover
$f: X \to Y$ and its image $D \subset Y$ (the branch divisor): inclusions $R
\hookrightarrow X$ and $D \hookrightarrow Y$, the restricted map $f|_R: R \to D$,
the property that $f^*\omega_Y$ degenerates along $R$, and the factorization
$f \circ \mathrm{incl}_R = \mathrm{incl}_D \circ (f|_R)$. -/
structure RamificationData
    {Ω_X : ℕ → Type*} {VF_X : Type*}
    {Ω_Y : ℕ → Type*} {VF_Y : Type*}
    [inst_X : DifferentialFormSpace Ω_X VF_X]
    [inst_Y : DifferentialFormSpace Ω_Y VF_Y]
    (bc : SymplecticBranchedCovering (inst_X := inst_X) (inst_Y := inst_Y)) where
  Ω_R : ℕ → Type*
  VF_R : Type*
  [inst_R : DifferentialFormSpace Ω_R VF_R]
  Ω_D : ℕ → Type*
  VF_D : Type*
  [inst_D : DifferentialFormSpace Ω_D VF_D]
  inclR : @DFSMorphism Ω_R VF_R Ω_X VF_X inst_R inst_X
  inclD : @DFSMorphism Ω_D VF_D Ω_Y VF_Y inst_D inst_Y
  fRestrict : @DFSMorphism Ω_R VF_R Ω_D VF_D inst_R inst_D
  pullback_degenerate_on_R :
    ¬ Function.Injective (fun (v : VF_R) =>
        inst_R.ι v (inclR.pullback (bc.f.pullback bc.target.ω)))
  factorization : ∀ {p : ℕ} (α : Ω_Y p),
    inclR.pullback (bc.f.pullback α) = fRestrict.pullback (inclD.pullback α)
