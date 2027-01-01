/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Divisors.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib
public import Def.v1.Atlas.ArithmeticGeometry.code.DegreePullback
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.DegreePullback
public import Lemma.Scheme.Atlas.v1.ArithmeticGeometry.code.RationalLineCriterion
public import Def.v1.Atlas.ArithmeticGeometry.code.RationalLineCriterion
public import Def.v1.Atlas.ArithmeticGeometry.code.Divisors.Part10
public import Abbrev.Type.Type.Type
@[expose] public section


namespace ClosedPoint.CurveWithOrd.CurveWithConstants

open CurveWithOrd CurveDivisor
variable {G : Type*} {C : Type*} [Group G] [MulAction G C]
section
variable {C : Type*} {F : Type*} [Field F] [FunctionFieldCurve C F]
section
variable {C : Type*} {k : Type*} {F : Type*} [Field k] [Field F]
  [Algebra k F] [CurveWithConstants C k F]
structure CurveMorphismData (C₁ : Type*) (C₂ : Type*) where
  toFun : C₁ → C₂
  ramificationIndex : C₁ → ℤ
  fiber : C₂ → Finset C₁
  fiber_maps_to : ∀ Q : C₂, ∀ P ∈ fiber Q, toFun P = Q
  fiber_complete : ∀ Q : C₂, ∀ P : C₁, toFun P = Q → P ∈ fiber Q
  residueFieldDegreeRatio : C₁ → ℤ
end
end

end ClosedPoint.CurveWithOrd.CurveWithConstants
