/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ConnectionsCurvature.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.DifferentialForms.Part2
public import Def.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part7
@[expose] public section
open Bundle NormedSpace
open scoped Manifold ContDiff Topology
open DifferentialFormSpace


/-- A vector bundle admits a holomorphic structure iff $\bar\partial_\nabla^2 = 0$. -/
structure HolomorphicVectorBundle
    (BundleValuedForms : ℕ → Type*) [∀ q, AddCommGroup (BundleValuedForms q)] where
  dbar_E : ∀ {q : ℕ}, BundleValuedForms q → BundleValuedForms (q + 1)
  dbar_add : ∀ {q : ℕ} (σ τ : BundleValuedForms q),
    dbar_E (σ + τ) = dbar_E σ + dbar_E τ
  dbar_squared : ∀ {q : ℕ} (σ : BundleValuedForms q), dbar_E (dbar_E σ) = 0
