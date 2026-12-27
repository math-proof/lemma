/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialGeometry/code/Intrinsic.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.DifferentialGeometry.code.Hypersurfaces
public import Theorem.Real.Atlas.v1.DifferentialGeometry.code.Hypersurfaces
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

noncomputable section

open Matrix Finset BigOperators

variable {n : ℕ}

namespace ChristoffelSymbols

def secondPartialDeriv (patch : HypersurfacePatch n)
    (x : Fin n → ℝ) (i j : Fin n) : Fin (n + 1) → ℝ :=
  fderiv ℝ (fun y => fderiv ℝ patch.f y (Pi.single j 1)) x (Pi.single i 1)

noncomputable def christoffelSymbol (patch : HypersurfacePatch n)
    (x : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  let G := firstFundamentalForm patch x
  let d2f := secondPartialDeriv patch x i j
  let tangentialCoeffs : Fin n → ℝ := fun l => d2f ⬝ᵥ (patch.partialDeriv x l)
  ((G⁻¹) *ᵥ tangentialCoeffs) k

noncomputable def partialDeriv {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ g x (Pi.single i 1)

end ChristoffelSymbols

namespace TensorDecomposition

variable {ι F : Type*} [Field F]

noncomputable def tensorT (S : ι → ι → ι → F) (i j k : ι) : F :=
  (S i j k + S j k i - S k i j) / 2

end TensorDecomposition
end
