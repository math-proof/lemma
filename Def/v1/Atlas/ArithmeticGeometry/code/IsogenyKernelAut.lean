module
public import Def.v1.Atlas.ArithmeticGeometry.code.Isogenies.Part3
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.Isogenies
public import Structure.v1.Atlas.ArithmeticGeometry.code.IsogenyKernelAut
open WeierstrassCurve


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/IsogenyKernelAut.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace EllipticCurveIsogeny

attribute [instance] KernelAutData.field_top KernelAutData.field_bot KernelAutData.algebra_inst

/-- Translation pullback restricted to $\ker\varphi_{\mathrm{hom}}$, viewed as an additive
homomorphism into `Additive (RingAut FunctionField)`. -/
def KernelAutData.translationPullbackHomOnKer
    {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    {φ_hom : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (data : KernelAutData φ_hom) :
    φ_hom.ker →+ Additive (RingAut data.FunctionField) where
  toFun P := Additive.ofMul (data.translationPullback P.val)
  map_zero' := by
    simp only [AddSubgroup.coe_zero]
    apply congrArg Additive.ofMul
    ext f : 1
    apply data.eval_ext
    intro R
    rw [data.eval_translationPullback, add_zero]
    rfl
  map_add' P Q := by
    simp only [AddSubgroup.coe_add]
    apply congrArg Additive.ofMul
    ext f : 1
    apply data.eval_ext
    intro R
    change data.eval (data.translationPullback (P.val + Q.val) f) R =
      data.eval ((data.translationPullback P.val * data.translationPullback Q.val) f) R
    rw [data.eval_translationPullback, RingAut.mul_apply, data.eval_translationPullback,
      data.eval_translationPullback, add_assoc]

end EllipticCurveIsogeny
