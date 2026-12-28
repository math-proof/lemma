/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Heights.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib
public import Theorem.v1.Atlas.ArithmeticGeometry.code.GaloisPlaceHelper
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.GaloisPlaceHelper
public import Def.v1.Atlas.ArithmeticGeometry.code.Heights.Part3
@[expose] public section
open Height MvPolynomial


namespace AbsoluteHeight

open scoped Classical
variable {K : Type*} [Field K] [NumberField K]
variable (W : WeierstrassCurve K) [W.IsElliptic]
structure IsWeilHeightOnCurve (h : W.toAffine.Point → ℝ) : Prop where
  doubling_bound : ∃ C : ℝ, ∀ P : W.toAffine.Point,
    |h ((2 : ℤ) • P) - 4 * h P| ≤ C
  height_nonneg_zero : 0 ≤ h 0
  northcott : ∀ B : ℝ, {P : W.toAffine.Point | h P ≤ B}.Finite

end AbsoluteHeight
