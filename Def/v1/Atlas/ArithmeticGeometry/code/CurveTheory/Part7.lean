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
public import Def.v1.Atlas.ArithmeticGeometry.code.CurveTheory.Part6
public import Instance.TopologicalSpace.DVROfFunctionField
public import Structure.ArithmeticGeometry.FunctionField_k.AbstractCurve.FG.Any_And_IsAlgebraicAdjoin_Brace.All_FunctionIsAlgebraic.TopologicalSpaceDVROfFunctionField

@[expose] public section

noncomputable section

open Module IsDiscreteValuationRing

namespace ArithmeticGeometry

section DVRNormalization

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

attribute [instance] SmoothProjectiveCurveData.instCR SmoothProjectiveCurveData.instID
  SmoothProjectiveCurveData.instDVR SmoothProjectiveCurveData.instAlg
  SmoothProjectiveCurveData.instFR SmoothProjectiveCurveData.instAlgKR
  SmoothProjectiveCurveData.instScalarTower

namespace FunctionField_k

variable {k : Type*} [Field k]

variable {F₁ : Type*} {F₂ : Type*} [Field F₁] [Field F₂]

section Lemma18_11_Helpers

attribute [instance] DVROfFunctionField.isDVR DVROfFunctionField.isFractionRing

@[reducible]
def AbstractCurve.toFunctionField_k {k F : Type*} [Field k] [Field F] [Algebra k F]
    (C : AbstractCurve k F) : FunctionField_k k F where
  finitelyGenerated := C.finitelyGenerated
  transcendenceDegreeOne := C.transcendenceDegreeOne
  algClosedInF := C.algClosedInF

def AbstractCurve.ofFunctionField_k (k F : Type*) [Field k] [Field F] [Algebra k F]
    [h : FunctionField_k k F] : AbstractCurve k F where
  finitelyGenerated := h.finitelyGenerated
  transcendenceDegreeOne := h.transcendenceDegreeOne
  algClosedInF := h.algClosedInF

end Lemma18_11_Helpers
end FunctionField_k
end DVRNormalization
end ArithmeticGeometry
end
