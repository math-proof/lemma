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
@[expose] public section
open Module IsDiscreteValuationRing


namespace ArithmeticGeometry.FunctionField_k

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
section
variable {k : Type*} [Field k]
variable {F₁ : Type*} {F₂ : Type*} [Field F₁] [Field F₂]
structure AbstractCurveIsomorphism
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    {n : ℕ} (C : SmoothProjectiveCurveData k K n) where
  pointEquiv : C.P ≃ DVROfFunctionField k K
  localRing_compat : ∀ p, Set.range (algebraMap (C.R p) K) = ((pointEquiv p).valRing : Set K)
  forward_continuous : @Continuous C.P (DVROfFunctionField k K)
    C.zariskiTopology AbstractCurve.zariskiTopology pointEquiv

  regularFunctions_compat : ∀ (U : Set (DVROfFunctionField k K)),
    (AbstractCurve.regularFunctions U).carrier =
      C.regularFunctions (pointEquiv.symm '' U)
end

end ArithmeticGeometry.FunctionField_k
