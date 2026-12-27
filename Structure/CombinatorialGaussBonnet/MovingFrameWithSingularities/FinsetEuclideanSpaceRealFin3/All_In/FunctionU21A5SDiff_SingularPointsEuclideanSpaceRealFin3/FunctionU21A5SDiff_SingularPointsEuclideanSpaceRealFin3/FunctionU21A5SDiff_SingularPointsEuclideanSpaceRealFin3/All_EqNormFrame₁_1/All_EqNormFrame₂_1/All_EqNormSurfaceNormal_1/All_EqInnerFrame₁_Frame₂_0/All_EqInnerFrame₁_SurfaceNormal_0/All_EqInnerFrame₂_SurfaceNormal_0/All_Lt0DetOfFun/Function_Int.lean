/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/GaussBonnet.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Def.v1.Atlas.DifferentialGeometry.code.GaussMapDegree.Part4
public import Lemma.Real.Atlas.v1.DifferentialGeometry.code.GaussMapDegree
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.Hypersurfaces
public import Def.v1.Atlas.DifferentialGeometry.code.Hypersurfaces
public import Def.v1.Atlas.DifferentialGeometry.code.GaussBonnet.Part3
@[expose] public section
open Finset Real


namespace CombinatorialGaussBonnet

variable (S : CompactCombinatorialSurface)
variable (T : SurfaceTriangulation)
variable {M : Set (Fin 3 → ℝ)} (τ : Triangulation M)
structure MovingFrameWithSingularities
    (M : Set (EuclideanSpace ℝ (Fin 3))) where
  singularPoints : Finset (EuclideanSpace ℝ (Fin 3))
  sing_in_M : ∀ p ∈ singularPoints, p ∈ M
  frame₁ : ↥(M \ ↑singularPoints) → EuclideanSpace ℝ (Fin 3)
  frame₂ : ↥(M \ ↑singularPoints) → EuclideanSpace ℝ (Fin 3)
  surfaceNormal : ↥(M \ ↑singularPoints) → EuclideanSpace ℝ (Fin 3)
  frame₁_unit : ∀ y : ↥(M \ ↑singularPoints), ‖frame₁ y‖ = 1
  frame₂_unit : ∀ y : ↥(M \ ↑singularPoints), ‖frame₂ y‖ = 1
  normal_unit : ∀ y : ↥(M \ ↑singularPoints), ‖surfaceNormal y‖ = 1
  frame_orthogonal : ∀ y : ↥(M \ ↑singularPoints),
    inner (𝕜 := ℝ) (frame₁ y) (frame₂ y) = 0
  frame₁_tangent : ∀ y : ↥(M \ ↑singularPoints),
    inner (𝕜 := ℝ) (frame₁ y) (surfaceNormal y) = 0
  frame₂_tangent : ∀ y : ↥(M \ ↑singularPoints),
    inner (𝕜 := ℝ) (frame₂ y) (surfaceNormal y) = 0
  frame_pos_oriented : ∀ y : ↥(M \ ↑singularPoints),
    0 < Matrix.det (Matrix.of fun (i j : Fin 3) =>
      (![frame₁ y, frame₂ y, surfaceNormal y] : Fin 3 → EuclideanSpace ℝ (Fin 3)) j i)
  multiplicity : ↥singularPoints → ℤ

end CombinatorialGaussBonnet
