/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Isogenies.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Structure.v1.Atlas.ArithmeticGeometry.code.Isogenies.Basic

public section

instance {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve F}
    [W₁.IsElliptic] [W₂.IsElliptic] :
    FunLike (EllipticCurveIsogeny W₁ W₂) W₁.toAffine.Point W₂.toAffine.Point where
  coe := EllipticCurveIsogeny.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr
