/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/MISBound.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Notation.Algebra.Power
open Finset BigOperators
open scoped Real
public section

/--
[mis_combinatorial_bound](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/MISBound.lean)
-/
theorem mis_combinatorial_bound
  (ρ ε' : ℝ) (h : ρ > 0) (h' : ρ < 1) (h'' : ε' > 0) :
  ∃ δ_MIS > 0, ∀ (k : ℕ) (f : (Fin k → Bool) → ℝ),
    (∀ x, f x ∈ Set.Icc (-1 : ℝ) 1) →
    (∀ i : Fin k,
      1 / (2 : ℝ) ^ k * ∑ x : Fin k → Bool, (f x - f (Function.update x i (!(x i))))² / 4 ≤ δ_MIS) →
    1 / (2 : ℝ) ^ k * ∑ x : Fin k → Bool, f x = 0 →
    1 / (2 : ℝ) ^ k * ∑ x : Fin k → Bool,
      f x * (1 / (2 : ℝ) ^ k * ∑ y : Fin k → Bool,
        (∏ i : Fin k, if x i = y i then (1 : ℝ) else ρ) * f y) ≤
      1 - 2 / π * Real.arccos ρ + ε' := by
  sorry
