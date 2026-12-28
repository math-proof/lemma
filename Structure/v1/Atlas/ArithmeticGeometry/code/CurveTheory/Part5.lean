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
public import Def.v1.Atlas.ArithmeticGeometry.code.CurveTheory.Part4
public import Structure.ArithmeticGeometry.BiratIso.Simeq.RationalMapToProj.RationalMapToProj.Any_AndNe_0All_EqSymm_CoordsBackward_Mul_Emb.Any_AndNe_0All_Eq_Mul_Emb
public import Structure.ArithmeticGeometry.CurveIso.Simeq.RationalMapToProj.RationalMapToProj.All_IsRegularAtForwardR.All_IsRegularAtBackwardR.Any_AndNe_0All_EqSymm_CoordsBackward_Mul_Emb.Any_AndNe_0All_Eq_Mul_Emb


public noncomputable section

open Module IsDiscreteValuationRing

namespace ArithmeticGeometry

section DVRNormalization

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

attribute [instance] SmoothProjectiveCurveData.instCR SmoothProjectiveCurveData.instID
  SmoothProjectiveCurveData.instDVR SmoothProjectiveCurveData.instAlg
  SmoothProjectiveCurveData.instFR SmoothProjectiveCurveData.instAlgKR
  SmoothProjectiveCurveData.instScalarTower

end DVRNormalization
end ArithmeticGeometry
end
