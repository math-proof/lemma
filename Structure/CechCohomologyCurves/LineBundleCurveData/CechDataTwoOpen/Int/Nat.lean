/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/CechCohomologyCurves.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Structure.v1.Atlas.AlgebraicGeometryI.code.CechCohomologyCurves
@[expose] public section


namespace CechCohomologyCurves

variable {k : Type*} [Field k]
/-- Čech data for a line bundle on a curve, packaged with the degree of the line bundle and the
genus of the curve. -/
structure LineBundleCurveData (k : Type*) [Field k] extends CechDataTwoOpen k where
  deg : ℤ
  genus : ℕ

end CechCohomologyCurves
