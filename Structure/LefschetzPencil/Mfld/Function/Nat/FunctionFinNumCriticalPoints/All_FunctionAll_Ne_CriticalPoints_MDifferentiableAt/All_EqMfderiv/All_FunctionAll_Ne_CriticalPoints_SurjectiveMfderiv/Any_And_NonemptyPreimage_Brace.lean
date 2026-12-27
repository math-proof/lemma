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
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds.Part3
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part12
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Structure.v1.Atlas.GeometryOfManifolds.code.LefschetzPencils.Part6
public import Class.BranchedCoverPerturbationData.FunctionNat.Type.DifferentialFormSpace.Nat2.Nat2.Real
public import Structure.HasAdjunctionData.Nat.Int.Int.Int.Int.EqChern_tangentSub2Mul_Genus.EqChern_normalSelfIntersection.EqC₁_evalAddChern_tangentChern_normal
public import Structure.RamificationData.FunctionNat.Type.DifferentialFormSpace_VF_R.FunctionNat.Type.DifferentialFormSpace_VF_D.DFSMorphism_VF_R_VF_XInst_RInst_X.DFSMorphism_VF_D_VF_YInst_DInst_Y.DFSMorphism_VF_R_VF_DInst_RInst_D.NotInjectiveFun_ΙInst_R_PullbackInclRPullbackF_ΩTargetBc.All_EqPullbackS_Pullback
public import Structure.ManifoldSymplecticForm.Nat.Function_Function_Real.All_Eq_NegForm.InjectiveForm
public import Structure.FiberSum.Function.Function.Injective.Injective.MDifferentiable.MDifferentiable.ManifoldSymplecticForm.ManifoldSymplecticForm.ManifoldSymplecticForm.EqAddHalfDimSympQ1HalfDimSymp₁.EqAddHalfDimSympQ1HalfDimSymp₂.Any_AndBijective_All_Any_Eq.Any_AndBijective_All_Any_Eq
@[expose] public section
open DifferentialFormSpace


/-- **Symplectic sum existence (manifold formulation).**

Given symplectic fiber-sum data $(M_1, M_2, Q)$ in the manifold-with-corners
formalism, there exists a smooth manifold $R$ carrying a symplectic form whose
half-dimension matches that of $M_1$. -/
structure LefschetzPencil.Mfld
    {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
    {H₄ : Type*} [TopologicalSpace H₄]
    (I₄ : ModelWithCorners ℝ E₄ H₄)
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂]
    (I₂ : ModelWithCorners ℝ E₂ H₂)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H₄ M] [IsManifold I₄ ⊤ M]
    (B₂ : Type*) [TopologicalSpace B₂] [ChartedSpace H₂ B₂] [IsManifold I₂ ⊤ B₂]
    where
  f : M → B₂
  numCriticalPoints : ℕ
  criticalPoints : Fin numCriticalPoints → M
  smooth_away : ∀ x : M, (∀ i, x ≠ criticalPoints i) →
    MDifferentiableAt I₄ I₂ f x
  deriv_zero_at_crit : ∀ i : Fin numCriticalPoints,
    mfderiv I₄ I₂ f (criticalPoints i) = 0
  hessian_nondegenerate : ∀ x : M, (∀ i, x ≠ criticalPoints i) →
    Function.Surjective (mfderiv I₄ I₂ f x)
  generic_fiber_nonempty : ∃ (b : B₂),
    (∀ i, f (criticalPoints i) ≠ b) ∧
    Set.Nonempty (f ⁻¹' {b})
