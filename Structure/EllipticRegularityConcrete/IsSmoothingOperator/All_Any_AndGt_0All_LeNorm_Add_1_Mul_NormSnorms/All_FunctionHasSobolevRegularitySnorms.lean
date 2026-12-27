/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/EllipticRegularityConcrete.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Def.v1.Atlas.GeometryOfManifolds.code.EllipticRegularityConcrete.Part3
@[expose] public section


namespace EllipticRegularityConcrete

/-- A smoothing (regularity-improving) operator: it gains one derivative in the Sobolev
scale and maps anything with finite Sobolev regularity into the smooth class $C^\infty$. -/
structure IsSmoothingOperator {n k : ℕ} (snorms : SobolevNorms n k)
    (S : DiffForm n (k + 1) → DiffForm n (k + 1)) where
  regularity_gain : ∀ (s : ℕ), ∃ (C : ℝ), C > 0 ∧
    ∀ (ξ : DiffForm n (k + 1)), snorms.norm (s + 1) (S ξ) ≤ C * snorms.norm s ξ
  maps_to_smooth : ∀ (s : ℕ) (ξ : DiffForm n (k + 1)),
    HasSobolevRegularity snorms s ξ → IsSmoothForm (S ξ)

end EllipticRegularityConcrete
