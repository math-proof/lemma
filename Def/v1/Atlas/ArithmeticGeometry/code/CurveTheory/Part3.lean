/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/CurveTheory.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import Def.v1.Atlas.ArithmeticGeometry.code.MorphismsCurves
public import Abbrev.v1.Atlas.ArithmeticGeometry.code.RegularLocalRings
public import Lemma.Scheme.Atlas.v1.ArithmeticGeometry.code.RegularLocalRings
public import Def.v1.Atlas.ArithmeticGeometry.code.CurveTheory.Part2
public import Structure.ArithmeticGeometry.RationalMapToProjectiveVariety.RationalMapToProj

@[expose] public section

noncomputable section

open Module IsDiscreteValuationRing

namespace ArithmeticGeometry

section DVRNormalization

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

def RationalMapToProjectiveVariety.IsMorphism {K : Type*} [Field K] {n : ℕ}
    {V : Set (Fin (n + 1) → K)}
    (φ : RationalMapToProjectiveVariety K n V)
    {P : Type*} (R : P → Type*)
    [∀ p, CommRing (R p)] [∀ p, IsDomain (R p)]
    [∀ p, Algebra (R p) K] [∀ p, IsFractionRing (R p) K] : Prop :=
  φ.toRationalMapToProj.ExtendsMorphism R

end DVRNormalization
end ArithmeticGeometry
end
