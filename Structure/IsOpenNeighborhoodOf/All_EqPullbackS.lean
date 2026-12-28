/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/WeinsteinNeighborhood.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.GeometryOfManifolds.code.SymplecticLinearAlgebra.Part3
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.MoserDarboux
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticStandardBasis
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.HamiltonianVectorFields
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticEvenDim
public import Theorem.v1.Atlas.GeometryOfManifolds.code.SymplecticStandardBasis
public import Def.v1.Atlas.GeometryOfManifolds.code.HamiltonianVectorFields.Part3
public import Def.v1.Atlas.GeometryOfManifolds.code.MoserDarboux.Part2
public import Structure.HasMoserFlowData.FunctionNatType.Type.DifferentialFormSpace_VF_U₀.DFSMorphism_VF_U₀_VF_MInst_U₀Inst_M.DFSMorphism_VF_X_VF_U₀Inst_XInst_U₀.FunctionNatType.Type.DifferentialFormSpace_VF_U₁.DFSMorphism_VF_U₁_VF_MInst_U₁Inst_M.DFSMorphism_VF_X_VF_U₁Inst_XInst_U₁.DFSMorphism_VF_U₀_VF_U₁Inst_U₀Inst_U₁.DFSMorphism_VF_U₁_VF_U₀Inst_U₁Inst_U₀.All_EqPullbackS.All_EqPullbackS.EqPullbackS.All_EqPullbackS.All_EqPullback_Pullback.All_EqPullback_Pullback.All_EqPullbackS
public import Def.v1.Atlas.GeometryOfManifolds.code.BlockMatrixLp
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.ODE.PicardLindelof
public import Def.v1.Atlas.GeometryOfManifolds.code.WeinsteinNeighborhood.Part4
public import Structure.HasDeformationRetract.DFSMorphism_VF_U_VF_X.All_EqPullback_Pullback.All_Function.All_Eq_SMul.All_Eq_Sub_Pullback_Pullback.All_EqPullback.All_ImpEqDInst_U_0ImpEqS
public import Structure.NormalBundleDFS.DFSMorphism_VF_X_VF_NX.DFSMorphism_VF_NX_VF_X.All_EqPullbackZeroSectionPullbackProjection
public import Structure.IsSubmanifoldInclusion.LeDimXDimM
@[expose] public section
open Module FiniteDimensional
open SymplecticLinearAlgebra
open DifferentialFormSpace


/-- Compatibility predicate stating that $U \subseteq N$ is an open neighborhood of
$X \subseteq N$: the inclusion $X \hookrightarrow N$ factors as
$X \hookrightarrow U \hookrightarrow N$ on differential forms. -/
structure IsOpenNeighborhoodOf
    {Ω_X : ℕ → Type*} {VF_X : Type*}
    {Ω_U : ℕ → Type*} {VF_U : Type*}
    {Ω_N : ℕ → Type*} {VF_N : Type*}
    [DifferentialFormSpace Ω_X VF_X]
    [inst_U : DifferentialFormSpace Ω_U VF_U]
    [DifferentialFormSpace Ω_N VF_N]
    (incl_X_N : DFSMorphism Ω_X VF_X Ω_N VF_N)
    (incl_U_N : @DFSMorphism Ω_U VF_U Ω_N VF_N inst_U _)
    (incl_X_U : @DFSMorphism Ω_X VF_X Ω_U VF_U _ inst_U) : Prop where
  compatible : ∀ {p : ℕ} (α : Ω_N p),
    incl_X_U.pullback (incl_U_N.pullback α) = incl_X_N.pullback α
