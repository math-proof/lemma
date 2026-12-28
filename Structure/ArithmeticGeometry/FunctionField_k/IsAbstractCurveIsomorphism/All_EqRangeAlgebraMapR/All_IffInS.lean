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
public import Def.v1.Atlas.ArithmeticGeometry.code.CurveTheory.Part9
public import Structure.ArithmeticGeometry.FunctionField_k.AbstractCurveIsomorphism.SimeqP_DVROfFunctionField.All_EqRange_ValRingPointEquiv.ContinuousP_DVROfFunctionField.All_EqCarrierRegularFunctions_RegularFunctions_PropertyPointEquivSymm
@[expose] public section
open Module IsDiscreteValuationRing


namespace ArithmeticGeometry.FunctionField_k

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
section
variable {k : Type*} [Field k]
variable {F₁ : Type*} {F₂ : Type*} [Field F₁] [Field F₂]
structure IsAbstractCurveIsomorphism
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (C : SmoothProjectiveCurveData k K n)
    (φ : C.P ≃ DVROfFunctionField k K) : Prop where
  localRing_eq : ∀ p, Set.range (algebraMap (C.R p) K) = ((φ p).valRing : Set K)
  regularFunctions_eq : ∀ (U : Set C.P) (f : K),
    f ∈ C.regularFunctions U ↔ f ∈ AbstractCurve.regularFunctions (φ '' U)
end

end ArithmeticGeometry.FunctionField_k
