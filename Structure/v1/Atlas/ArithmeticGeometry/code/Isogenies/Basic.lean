/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/Isogenies.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Def.v1.Atlas.ArithmeticGeometry.code.IsMorphismOfCurves

public section

open WeierstrassCurve

structure EllipticCurveIsogeny {F : Type*} [Field F] [DecidableEq F]
    (W₁ W₂ : WeierstrassCurve F) [W₁.IsElliptic] [W₂.IsElliptic] where
  toFun : W₁.toAffine.Point → W₂.toAffine.Point
  is_morphism : IsMorphismOfCurves toFun
  surjective : Function.Surjective toFun
  map_zero : toFun 0 = 0

namespace EllipticCurveIsogeny

variable {k : Type*} [Field k] [DecidableEq k]
    {W₁ W₂ : WeierstrassCurve k} [W₁.IsElliptic] [W₂.IsElliptic]

/-- The function-field extension data associated to an isogeny $\varphi$: a pair of
fields $k(E_1) \supseteq \varphi^* k(E_2)$ with the inclusion as an algebra map. -/
structure FunctionFieldExtension (φ : EllipticCurveIsogeny W₁ W₂) where
  FunctionField : Type
  PullbackField : Type
  [field_top : Field FunctionField]
  [field_bot : Field PullbackField]
  [algebra_inst : Algebra PullbackField FunctionField]

end EllipticCurveIsogeny
