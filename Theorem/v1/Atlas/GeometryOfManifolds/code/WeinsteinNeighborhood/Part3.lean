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
public import Structure.v1.Atlas.GeometryOfManifolds.code.WeinsteinNeighborhood
set_option autoImplicit false

open Module FiniteDimensional
open SymplecticLinearAlgebra
open DifferentialFormSpace

public section

/-- Cartan's magic formula applied to a chosen "scaling" vector field $V$:
$d\iota_V \beta + \iota_V d\beta = \mathcal{L}_V \beta$. -/
theorem cartan_for_scaling_field
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (V : VF) {p : ℕ} (β : Ω (p + 1)) :
    inst.d (inst.ι V β) + inst.ι V (inst.d β) = inst.L V β := by
  rw [cartan_formula]

/-- Derivation of the chain homotopy formula $dK + Kd = \mathrm{id} - \pi^* i^*$ from
Cartan's formula together with a "fundamental theorem of calculus" identity
$\Phi(\mathcal{L}_V \beta) = \beta - \pi^*(i^*\beta)$, where $K := \Phi \circ \iota_V$. -/
theorem homotopy_formula_from_cartan_and_ftc
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    {Ω_X : ℕ → Type*} {VF_X : Type*} [inst_X : DifferentialFormSpace Ω_X VF_X]
    (i : DFSMorphism Ω_X VF_X Ω VF)
    (π : DFSMorphism Ω VF Ω_X VF_X)
    (V : VF) (Φ : ∀ {p : ℕ}, Ω p → Ω p) (K : ∀ {p : ℕ}, Ω (p + 1) → Ω p)

    (hK_def : ∀ {p : ℕ} (β : Ω (p + 1)), K β = Φ (inst.ι V β))

    (hΦ_add : ∀ {p : ℕ} (γ₁ γ₂ : Ω p), Φ (γ₁ + γ₂) = Φ γ₁ + Φ γ₂)

    (hΦ_d : ∀ {p : ℕ} (γ : Ω p), inst.d (Φ γ) = Φ (inst.d γ))

    (hFTC : ∀ {p : ℕ} (β : Ω (p + 1)), Φ (inst.L V β) = β - π.pullback (i.pullback β))
    {p : ℕ} (β : Ω (p + 1)) :
    inst.d (K β) + K (inst.d β) = β - π.pullback (i.pullback β) := by

  rw [hK_def β]


  rw [hK_def (inst.d β)]


  rw [hΦ_d (inst.ι V β)]


  rw [← hΦ_add]


  rw [cartan_for_scaling_field V β]


  exact hFTC β

/-- $\mathbb{R}$-linearity of $K = \Phi \circ \iota_V$ in its argument, derived from the
linearity of $\iota_V$ and the scalar-multiplicativity of $\Phi$. -/
theorem K_smul_from_axioms
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (V : VF) (Φ : ∀ {p : ℕ}, Ω p → Ω p)

    (hΦ_smul : ∀ {p : ℕ} (r : ℝ) (γ : Ω p), Φ (r • γ) = r • Φ γ)
    {p : ℕ} (r : ℝ) (α : Ω (p + 1)) :
    Φ (inst.ι V (r • α)) = r • Φ (inst.ι V α) := by
  rw [inst.ι_smul]
  exact hΦ_smul r (inst.ι V α)

/-- $K\beta = \Phi(\iota_V \beta)$ pulls back to zero on $X$, since $\iota_V$ already does
and $\Phi$ preserves vanishing on $X$. -/
theorem K_vanishes_on_X_from_axioms
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    {Ω_X : ℕ → Type*} {VF_X : Type*} [_inst_X : DifferentialFormSpace Ω_X VF_X]
    (i : DFSMorphism Ω_X VF_X Ω VF)
    (V : VF) (Φ : ∀ {p : ℕ}, Ω p → Ω p)

    (hιV_vanish : ∀ {p : ℕ} (β : Ω (p + 1)), i.pullback (inst.ι V β) = 0)

    (hΦ_preserve : ∀ {p : ℕ} (γ : Ω p), i.pullback γ = 0 → i.pullback (Φ γ) = 0)
    {p : ℕ} (β : Ω (p + 1)) :
    i.pullback (Φ (inst.ι V β)) = 0 := by
  exact hΦ_preserve (inst.ι V β) (hιV_vanish β)


