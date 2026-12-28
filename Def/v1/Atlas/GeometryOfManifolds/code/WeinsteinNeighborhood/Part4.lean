/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/WeinsteinNeighborhood.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.GeometryOfManifolds.code.SymplecticLinearAlgebra.Part3
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticLinearAlgebra
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticManifolds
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
public import Theorem.v1.Atlas.GeometryOfManifolds.code.WeinsteinNeighborhood.Part3
public import Structure.HasTubularHomotopyPrimitives.DFSMorphism_VF_VF_X.All_EqPullback_Pullback.VF.All_Function.All_Eq_Add.All_Eq_SMul.All_EqDInst.All_Eq_Sub_Pullback_Pullback.All_EqPullback_ΙInst.All_EqPullbackS

@[expose] public section

set_option autoImplicit false

open Module FiniteDimensional
open SymplecticLinearAlgebra
open DifferentialFormSpace


/-- Construct a `HasRelativeHomotopyOperator` from the more granular tubular
homotopy primitives, via $K := \Phi \circ \iota_V$. -/
noncomputable def hasRelativeHomotopyOperator_of_primitives
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    {Ω_X : ℕ → Type*} {VF_X : Type*} [inst_X : DifferentialFormSpace Ω_X VF_X]
    (i : DFSMorphism Ω_X VF_X Ω VF)
    (hp : HasTubularHomotopyPrimitives Ω VF Ω_X VF_X i)
    : HasRelativeHomotopyOperator Ω VF Ω_X VF_X i where
  π := hp.π
  retraction := hp.retraction
  K β := hp.Φ (inst.ι hp.V β)
  K_smul r α := K_smul_from_axioms hp.V hp.Φ hp.Φ_smul r α
  homotopy_formula β := homotopy_formula_from_cartan_and_ftc i hp.π hp.V hp.Φ
    (fun β => hp.Φ (inst.ι hp.V β))
    (fun β => rfl) hp.Φ_add hp.Φ_d hp.Φ_FTC β
  K_vanishes_on_X β := (hp.Φ_fix_X (inst.ι hp.V β)).trans (hp.ιV_vanish_on_X β)


