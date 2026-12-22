/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/BooleanFunctions/code/RussoMargulis.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Real.Basic
public import Def.v1.Atlas.BooleanFunctions.code.Monotone
public import Lemma.Bool.Atlas.v1.BooleanFunctions.code.Monotone.booleanFourier.bool.false_true_of_le_ne
public import Lemma.Bool.Atlas.v1.BooleanFunctions.code.Monotone.booleanFourier.chi_singleton
public import Lemma.Bool.Atlas.v1.BooleanFunctions.code.Monotone.booleanFourier.flipCoord_flipCoord
public import Lemma.Bool.Atlas.v1.BooleanFunctions.code.Monotone.booleanFourier.flipCoord_ne_self'
public import Lemma.Bool.Atlas.v1.BooleanFunctions.code.Monotone.booleanFourier.le_flipCoord_of_false
public import Lemma.Bool.Atlas.v1.BooleanFunctions.code.Monotone.booleanFourier.flipCoord_le_of_true
public import Lemma.Bool.Atlas.v1.BooleanFunctions.code.Monotone.booleanFourier.monotone_fourierCoeff_singleton_eq_influence

@[expose] public section

namespace BooleanFourier

open Finset BigOperators

def flipBit {n : ℕ} (x : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  Function.update x i (!x i)

noncomputable def pBiasedWeight (n : ℕ) (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if x i then p else (1 - p)

noncomputable def pBiasedExpectation {n : ℕ} (f : (Fin n → Bool) → Bool) (p : ℝ) : ℝ :=
  ∑ x : Fin n → Bool, pBiasedWeight n p x * if f x then 1 else 0

noncomputable def pBiasedInfluence {n : ℕ} (f : (Fin n → Bool) → Bool)
    (i : Fin n) (p : ℝ) : ℝ :=
  ∑ x : Fin n → Bool, pBiasedWeight n p x *
    if f x ≠ f (flipBit x i) then 1 else 0

end BooleanFourier
