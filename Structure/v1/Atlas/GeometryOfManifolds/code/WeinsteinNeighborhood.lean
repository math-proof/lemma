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
public import Def.v1.Atlas.GeometryOfManifolds.code.WeinsteinNeighborhood.Part3
public section

set_option autoImplicit false

open Module FiniteDimensional
open SymplecticLinearAlgebra
open DifferentialFormSpace


/-- A *relative homotopy operator* for an inclusion $i : X \hookrightarrow U$ packages
the chain-level data showing that $i^*$ is a homotopy equivalence:
a retraction $\pi : U \to X$, a chain homotopy
$K : \Omega^{p+1}(U) \to \Omega^p(U)$ satisfying
$dK + Kd = \mathrm{id} - \pi^* i^*$, and the additional condition $i^* K = 0$
(so that primitives vanish on $X$). -/
structure HasRelativeHomotopyOperator
    (Ω : ℕ → Type*) (VF : Type*) [inst : DifferentialFormSpace Ω VF]
    (Ω_X : ℕ → Type*) (VF_X : Type*) [inst_X : DifferentialFormSpace Ω_X VF_X]
    (i : DFSMorphism Ω_X VF_X Ω VF) where
  π : DFSMorphism Ω VF Ω_X VF_X
  retraction : ∀ {p : ℕ} (α : Ω_X p), i.pullback (π.pullback α) = α
  K : ∀ {p : ℕ}, Ω (p + 1) → Ω p
  K_smul : ∀ {p : ℕ} (r : ℝ) (α : Ω (p + 1)), K (r • α) = r • K α
  homotopy_formula : ∀ {p : ℕ} (β : Ω (p + 1)),
    inst.d (K β) + K (inst.d β) = β - π.pullback (i.pullback β)
  K_vanishes_on_X : ∀ {p : ℕ} (β : Ω (p + 1)), i.pullback (K β) = 0


