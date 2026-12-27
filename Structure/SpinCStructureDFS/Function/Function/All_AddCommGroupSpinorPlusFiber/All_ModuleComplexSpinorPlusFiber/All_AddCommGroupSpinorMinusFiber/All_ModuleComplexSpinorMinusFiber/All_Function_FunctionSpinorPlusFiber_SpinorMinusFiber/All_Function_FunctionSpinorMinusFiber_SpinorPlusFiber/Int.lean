/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/BundleDFS.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Analysis.Complex.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.BundleDFS.Part3
public import Structure.NormalBundleData.Function.Function.All_AddCommGroupNormalFiber.All_ModuleRealNormalFiber.Nat
@[expose] public section
open scoped Manifold
open Bundle


/-- A $\operatorname{Spin}^{\mathbb{C}}$ structure on $M$: complex spinor bundles $W^+, W^-$ with Clifford multiplication maps $\gamma_{\pm} : TM \otimes W^{\pm} \to W^{\mp}$ and first Chern class $c_1$ of the determinant line bundle. -/
structure SpinCStructureDFS
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM]
    (I : ModelWithCorners ℝ EM HM)
    (M : Type*) [TopologicalSpace M] [ChartedSpace HM M]
    [IsManifold I ⊤ M] where
  SpinorPlusFiber : M → Type*
  SpinorMinusFiber : M → Type*
  instACG_plus : ∀ x, AddCommGroup (SpinorPlusFiber x)
  instMod_plus : ∀ x, Module ℂ (SpinorPlusFiber x)
  instACG_minus : ∀ x, AddCommGroup (SpinorMinusFiber x)
  instMod_minus : ∀ x, Module ℂ (SpinorMinusFiber x)
  γ_plus_to_minus : ∀ x, TangentSpace I x → (SpinorPlusFiber x →ₗ[ℂ] SpinorMinusFiber x)
  γ_minus_to_plus : ∀ x, TangentSpace I x → (SpinorMinusFiber x →ₗ[ℂ] SpinorPlusFiber x)
  c₁ : ℤ
