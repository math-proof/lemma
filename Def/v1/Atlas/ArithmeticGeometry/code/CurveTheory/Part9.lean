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
public import Theorem.v1.Atlas.ArithmeticGeometry.code.CurveTheory.Part2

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

noncomputable def SmoothProjectiveCurveData.pointToDVR
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (C : SmoothProjectiveCurveData k K n) (p : C.P) : DVROfFunctionField k K where
  valRing := C.pointValSubring p
  contains_k := C.contains_k p
  isDVR := C.pointValSubring_isDVR p
  isFractionRing := inferInstance

def SmoothProjectiveCurveData.vanishesAt
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (C : SmoothProjectiveCurveData k K n) (p : C.P) (f : K) : Prop :=
  ∃ (hf : f ∈ (C.pointValSubring p : Set K)),
    ¬IsUnit (⟨f, hf⟩ : C.pointValSubring p)

def SmoothProjectiveCurveData.zariskiTopology
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (C : SmoothProjectiveCurveData k K n) : TopologicalSpace C.P :=
  TopologicalSpace.generateFrom
    {U | ∃ (f : K), U = {p | ¬FunctionField_k.SmoothProjectiveCurveData.vanishesAt C p f}}

def SmoothProjectiveCurveData.regularFunctions
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (C : SmoothProjectiveCurveData k K n) (U : Set C.P) : Set K :=
  {f : K | ∀ p ∈ U, f ∈ (C.pointValSubring p : Set K)}

public alias _root_.ArithmeticGeometry.SmoothProjectiveCurveData.pointToDVR :=
  ArithmeticGeometry.FunctionField_k.SmoothProjectiveCurveData.pointToDVR
public alias _root_.ArithmeticGeometry.SmoothProjectiveCurveData.vanishesAt :=
  ArithmeticGeometry.FunctionField_k.SmoothProjectiveCurveData.vanishesAt
public alias _root_.ArithmeticGeometry.SmoothProjectiveCurveData.zariskiTopology :=
  ArithmeticGeometry.FunctionField_k.SmoothProjectiveCurveData.zariskiTopology
public alias _root_.ArithmeticGeometry.SmoothProjectiveCurveData.regularFunctions :=
  ArithmeticGeometry.FunctionField_k.SmoothProjectiveCurveData.regularFunctions

end Lemma18_11_Helpers
end FunctionField_k
end DVRNormalization
end ArithmeticGeometry
end
