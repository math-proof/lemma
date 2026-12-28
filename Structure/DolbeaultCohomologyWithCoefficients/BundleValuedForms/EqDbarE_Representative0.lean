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
public import Structure.HolomorphicVectorBundle.All_FunctionBundleValuedFormsS.All_EqDbar_E_AddDbar_ES.All_EqDbar_EDbar_E_0
@[expose] public section
open Bundle NormedSpace
open scoped Manifold ContDiff Topology
open DifferentialFormSpace


/-- A $\bar\partial_E$-closed form of bidegree $(0,q)$ with values in $E$, representing a
Dolbeault cohomology class in $H^{0,q}(M, E)$. -/
structure DolbeaultCohomologyWithCoefficients
    {BundleValuedForms : ℕ → Type*} [∀ q, AddCommGroup (BundleValuedForms q)]
    (E : HolomorphicVectorBundle BundleValuedForms)
    (q : ℕ) where
  representative : BundleValuedForms q
  is_closed : E.dbar_E representative = 0
