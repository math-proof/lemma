/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplectomorphismFixedPoints.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
public import Mathlib.Topology.Order
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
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
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.ODE.PicardLindelof
public import Def.v1.Atlas.GeometryOfManifolds.code.WeinsteinNeighborhood.Part5
public import Class.CotangentBundleDFS.FunctionNat.Type.FunctionNat.Type.DifferentialFormSpace.DifferentialFormSpace
public import Structure.IsClosedSubmanifold.All_Any_EqPullback
public import Structure.TubularNeighborhoodGeometricData.FunctionNat.Type.DifferentialFormSpace_VF_U.DFSMorphism_VF_X_VF_UInst_XInst_U.Nat2.Nat2.EqDInst_U_0.EqDInst_U_0.InjectiveFun_ΙInst_U.InjectiveFun_ΙInst_U.FunctionNat.Type.DifferentialFormSpace_VF_V.DFSMorphism_VF_U_VF_VInst_UInst_V.DFSMorphism_VF_V_VF_UInst_VInst_U.SymplecticManifold_VF_VInst_V.DFSMorphism_VF_X_VF_VInst_XInst_V.All_EqPullback_Pullback.All_EqPullback_Pullback.EqPullback_Ω.All_EqPullbackS.DFSMorphism_VF_U_VF_TXInst_UInst_TX.DFSMorphism_VF_V_VF_MInst_VInst_M.All_EqPullbackS.All_EqPullbackS
public import Class.HasMoserInfrastructure.FunctionNatType.Type.DifferentialFormSpace.FunctionNat.Type.DifferentialFormSpace.DFSMorphism
public import Class.HasLagrangianTubularData.FunctionNat.Type.FunctionNat.Type.FunctionNat.Type.DifferentialFormSpace.DifferentialFormSpace.DifferentialFormSpace.CotangentBundleDFS.SymplecticManifold.DFSMorphism.IsLagrangianSubmanifold
public import Structure.DFSPointEvalX.Function_Function_Prop
public import Structure.HasH1Vanishing.All_ImpEq_0Any_Eq_DInst_X
public import Structure.C1CloseLagrangian.Nat1.EqDInst_X_0.All_IffIn_Brace_IsZeroAtPtEval
public import Class.IsLagrangianEmbedding_mfld.Type.NormedAddCommGroup.NormedSpaceReal.Type.TopologicalSpace.ModelWithCornersReal.Type.TopologicalSpace.ChartedSpace.IsManifold.Type.TopologicalSpace.ChartedSpace.IsManifold.Function
public import Class.HasVanishingH1_mfld.Type.NormedAddCommGroup.NormedSpaceReal.Type.TopologicalSpace.ModelWithCornersReal.Type.TopologicalSpace.ChartedSpace.IsManifold
public import Structure.C1CloseSubmanifold_mfld.Function_Prop.Function_Real.ContMDiff_ModelWithCornersSelfRealS.All_IffIsIntersectionPt_EqMfderiv_ModelWithCornersSelfRealS
public import Structure.C1CloseLagrangianMfld.Function_Real.ContMDiff_ModelWithCornersSelfRealS.Function_Prop.All_IffIsIntersectionPt_EqMfderiv_ModelWithCornersSelfRealS
public import Structure.HasH1Vanishing_Mathlib.All_ImpAll_Eq_0Any_All_EqExtDeriv
public import Structure.WeinsteinTubular.Opens.All_In.OpensProd.All_In.DiffeomorphModelWithCornersSelfRealProd.All_In_Range.True
public import Structure.tubular_neighborhood_theorem_book_Mathlib.Opens.All_In.OpensProd.All_In.DiffeomorphModelWithCornersSelfRealProd.All_In_Range
public import Structure.C1CloseLagrangian_Mathlib.Function.Function_Function_Real.All_EqExtDeriv.Function_Prop.All_IffIsZeroAt_Eq_0
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.WeinsteinNeighborhood
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplectomorphismFixedPoints

@[expose] public section

set_option autoImplicit false


noncomputable section

open Filter Topology


/-- $\varphi : M \to M$ is a symplectomorphism if $\varphi^* \omega = \omega$, i.e. $\omega_{\varphi(x)}(d\varphi_x v, d\varphi_x w) = \omega_x(v, w)$. -/
def IsSymplectomorphism
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (ω : SymplecticForm I M)
    (φ : M → M) : Prop :=
  ∀ (x : M) (v w : E),
    ω.form (φ x) (mfderiv I I φ x v) (mfderiv I I φ x w) = ω.form x v w

/-- $x$ is a critical point of $f : M \to \mathbb{R}$ if $df_x = 0$. -/
def IsCriticalPt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (f : M → ℝ) (x : M) : Prop :=
  mfderiv I (modelWithCornersSelf ℝ ℝ) f x = 0

/-- A $1$-form $\mu : M \to E^*$ is closed if its derivative is symmetric: $D\mu_x(v)(w) = D\mu_x(w)(v)$. -/
def IsClosed1Form
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (μ : M → (E →L[ℝ] ℝ)) : Prop :=
  ∀ (x : M) (v w : E),
    (show E →L[ℝ] ℝ from mfderiv I (modelWithCornersSelf ℝ (E →L[ℝ] ℝ)) μ x v) w =
    (show E →L[ℝ] ℝ from mfderiv I (modelWithCornersSelf ℝ (E →L[ℝ] ℝ)) μ x w) v

/-- $H^1(M, \mathbb{R}) = 0$: every smooth closed $1$-form on $M$ is exact, i.e. $\mu = dh$ for some smooth $h$. -/
def DeRhamH1Vanishes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] : Prop :=
  ∀ (μ : M → (E →L[ℝ] ℝ)),
    ContMDiff I (modelWithCornersSelf ℝ (E →L[ℝ] ℝ)) ⊤ μ →
    IsClosed1Form I μ →
    ∃ (h : M → ℝ), ContMDiff I (modelWithCornersSelf ℝ ℝ) ⊤ h ∧
      ∀ x : M, mfderiv I (modelWithCornersSelf ℝ ℝ) h x = μ x

/-- $\varphi$ is $C^1$-close to the identity: smooth, with $\|d\varphi_x - \mathrm{id}\| < 1$ at every point. -/
def IsC1CloseToId
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (φ : M → M) : Prop :=
  ContMDiff I I ⊤ φ ∧
    ∀ (x : M), ‖(show E →L[ℝ] E from mfderiv I I φ x) -
      ContinuousLinearMap.id ℝ E‖ < 1

end
