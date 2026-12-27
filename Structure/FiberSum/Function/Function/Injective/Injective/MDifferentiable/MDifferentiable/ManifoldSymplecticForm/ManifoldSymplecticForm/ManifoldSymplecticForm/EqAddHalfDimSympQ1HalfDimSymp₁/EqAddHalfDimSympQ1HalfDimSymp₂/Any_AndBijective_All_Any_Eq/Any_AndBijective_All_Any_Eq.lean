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
