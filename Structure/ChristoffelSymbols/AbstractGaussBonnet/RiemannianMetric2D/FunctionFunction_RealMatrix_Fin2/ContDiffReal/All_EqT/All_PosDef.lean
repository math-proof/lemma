/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Intrinsic.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib
@[expose] public section
open Matrix Finset BigOperators


namespace ChristoffelSymbols.AbstractGaussBonnet

open MeasureTheory
attribute [local instance] Matrix.normedAddCommGroup
attribute [local instance] Matrix.normedSpace
variable {n : ℕ}
structure RiemannianMetric2D where
  G : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ
  smooth : ContDiff ℝ ⊤ G
  symmetric : ∀ x, (G x)ᵀ = G x
  posDef : ∀ x, (G x).PosDef

end ChristoffelSymbols.AbstractGaussBonnet
