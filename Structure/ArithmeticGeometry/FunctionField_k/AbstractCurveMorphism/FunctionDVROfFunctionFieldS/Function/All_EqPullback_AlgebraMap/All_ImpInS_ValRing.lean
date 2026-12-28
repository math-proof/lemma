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
public import Def.v1.Atlas.ArithmeticGeometry.code.CurveTheory.Part7
@[expose] public section
open Module IsDiscreteValuationRing


namespace ArithmeticGeometry.FunctionField_k

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
section
variable {k : Type*} [Field k]
variable {F₁ : Type*} {F₂ : Type*} [Field F₁] [Field F₂]
structure AbstractCurveMorphism (k F₁ F₂ : Type*) [Field k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra k F₂] where
  toFun : DVROfFunctionField k F₁ → DVROfFunctionField k F₂
  pullback : F₂ →+* F₁
  pullback_comp : ∀ (a : k), pullback (algebraMap k F₂ a) = algebraMap k F₁ a
  pullback_regular : ∀ (P : DVROfFunctionField k F₁) (f : F₂),
    f ∈ (toFun P).valRing → pullback f ∈ P.valRing
end

end ArithmeticGeometry.FunctionField_k
