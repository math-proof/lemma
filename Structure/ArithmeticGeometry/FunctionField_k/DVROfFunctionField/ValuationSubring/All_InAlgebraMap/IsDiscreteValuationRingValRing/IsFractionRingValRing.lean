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
public import Instance.v1.Atlas.ArithmeticGeometry.code.CurveTheory
@[expose] public section
open Module IsDiscreteValuationRing


namespace ArithmeticGeometry.FunctionField_k

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
section
variable {k : Type*} [Field k]
variable {F₁ : Type*} {F₂ : Type*} [Field F₁] [Field F₂]
structure DVROfFunctionField (k F : Type*) [Field k] [Field F] [Algebra k F] where
  valRing : ValuationSubring F
  contains_k : ∀ (a : k), algebraMap k F a ∈ valRing
  isDVR : IsDiscreteValuationRing valRing
  isFractionRing : IsFractionRing valRing F
end

end ArithmeticGeometry.FunctionField_k
