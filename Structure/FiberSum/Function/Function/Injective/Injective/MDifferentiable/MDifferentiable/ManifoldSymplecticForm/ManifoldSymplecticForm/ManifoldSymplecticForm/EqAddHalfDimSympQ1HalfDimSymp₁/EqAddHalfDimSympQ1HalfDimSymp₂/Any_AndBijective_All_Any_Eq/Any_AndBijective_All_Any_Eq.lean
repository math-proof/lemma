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
public import Structure.RamificationData.FunctionNat.Type.DifferentialFormSpace_VF_R.FunctionNat.Type.DifferentialFormSpace_VF_D.DFSMorphism_VF_R_VF_XInst_RInst_X.DFSMorphism_VF_D_VF_YInst_DInst_Y.DFSMorphism_VF_R_VF_DInst_RInst_D.NotInjectiveFun_ΙInst_R_PullbackInclRPullbackF_ΩTargetBc.All_EqPullbackS_Pullback
public import Structure.ManifoldSymplecticForm.Nat.Function_Function_Real.All_Eq_NegForm.InjectiveForm
@[expose] public section
open DifferentialFormSpace


/-- **Symplectic fiber-sum data** in the manifold-with-corners formalism: two
symplectic manifolds $M_1, M_2$ with a common codimension-2 submanifold $Q$,
smooth injective embeddings $\iota_j: Q \hookrightarrow M_j$, matching dimensions,
and chosen trivializations of the normal $\mathbb R^2$-bundles of $Q$ in $M_1$
and $M_2$ along the zero section. -/
structure FiberSum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (M₁ M₂ Q : Type*)
    [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ⊤ M₁]
    [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ⊤ M₂]
    [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ⊤ Q] where
  ι₁ : Q → M₁
  ι₂ : Q → M₂
  ι₁_injective : Function.Injective ι₁
  ι₂_injective : Function.Injective ι₂
  ι₁_smooth : MDifferentiable I I ι₁
  ι₂_smooth : MDifferentiable I I ι₂
  symp₁ : ManifoldSymplecticForm I M₁
  symp₂ : ManifoldSymplecticForm I M₂
  sympQ : ManifoldSymplecticForm I Q
  codim_two₁ : sympQ.halfDim + 1 = symp₁.halfDim
  codim_two₂ : sympQ.halfDim + 1 = symp₂.halfDim
  normalBundleTriv₁ : ∃ (U₁ : Set M₁) (φ₁ : U₁ → Q × (Fin 2 → ℝ)),
    Function.Bijective φ₁ ∧

    (∀ q : Q, ∃ h : ι₁ q ∈ U₁, φ₁ ⟨ι₁ q, h⟩ = (q, 0))
  normalBundleTriv₂ : ∃ (U₂ : Set M₂) (φ₂ : U₂ → Q × (Fin 2 → ℝ)),
    Function.Bijective φ₂ ∧
    (∀ q : Q, ∃ h : ι₂ q ∈ U₂, φ₂ ⟨ι₂ q, h⟩ = (q, 0))
