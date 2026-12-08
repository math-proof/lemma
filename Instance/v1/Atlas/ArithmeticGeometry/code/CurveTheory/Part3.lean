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
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.RegularLocalRings
public import Def.v1.Atlas.ArithmeticGeometry.code.CurveTheory.Part8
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

noncomputable instance SmoothProjectiveCurveData.pointValSubring_isDVR
    {k K : Type u} [Field k] [Field K] [Algebra k K] {n : ℕ} (C : SmoothProjectiveCurveData k K n) (p : C.P) :
    IsDiscreteValuationRing (FunctionField_k.SmoothProjectiveCurveData.pointValSubring C p) := by
  have : IsDomain (FunctionField_k.SmoothProjectiveCurveData.pointValSubring C p) :=
    Subring.instIsDomainSubtypeMem _
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
    (RingEquiv.ofBijective
      ((algebraMap (C.R p) K).codRestrict
        (FunctionField_k.SmoothProjectiveCurveData.pointValSubring C p).toSubring
        (fun r => ⟨r, rfl⟩))
      ⟨fun _ _ h => IsFractionRing.injective (C.R p) K (Subtype.ext_iff.mp h),
       fun ⟨_, r, rfl⟩ => ⟨r, rfl⟩⟩)

public alias _root_.ArithmeticGeometry.SmoothProjectiveCurveData.pointValSubring_isDVR :=
  ArithmeticGeometry.FunctionField_k.SmoothProjectiveCurveData.pointValSubring_isDVR

end Lemma18_11_Helpers
end FunctionField_k
end DVRNormalization
end ArithmeticGeometry
end
