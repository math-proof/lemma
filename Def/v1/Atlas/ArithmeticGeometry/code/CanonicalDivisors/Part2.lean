/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/CanonicalDivisors.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import Structure.v1.Atlas.ArithmeticGeometry.code.CanonicalDivisors

@[expose] public section

namespace CanonicalDivisors

variable {F : Type*} [Field F] {Div : Type*} [AddCommGroup Div]
  {Ω : Type*} [Zero Ω] {Place : Type*}
  (divF : F → Div) (divΩ : Ω → Div) (ordP : Place → Div → ℤ)

def div_differential (ω : Ω) : Div := divΩ ω

def IsCanonical (D : Div) : Prop :=
  ∃ ω : Ω, ω ≠ 0 ∧ D = divΩ ω

def ordOmega (P : Place) (ω : Ω) : ℤ := ordP P (divΩ ω)


def LinearlyEquivalent (D₁ D₂ : Div) : Prop :=
  ∃ f : F, f ≠ 0 ∧ D₂ = D₁ + divF f

end CanonicalDivisors
