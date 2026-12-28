module
import all Def.v1.Atlas.EllipticCurves.code.DivisionPolynomials.Part4
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Polynomial.Wronskian
public import Mathlib.FieldTheory.SeparableDegree
public import Def.v1.Atlas.EllipticCurves.code.IsogenyKernels.Part4
public import Lemma.Complex.Atlas.v1.EllipticCurves.code.IsogenyKernels
public import Lemma.Complex.Atlas.v1.EllipticCurves.code.Isogenies
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.TorsionEndomorphism
public import Def.v1.Atlas.EllipticCurves.code.Isogenies.Part13
public import Lemma.Complex.Atlas.v1.EllipticCurves.code.Lemma53
public import Def.v1.Atlas.EllipticCurves.code.TorsionEndomorphism.Part3
public import Def.v1.Atlas.EllipticCurves.code.DivisionPolynomials.Part4
public import Structure.ShortWeierstrassCurve.VeluDeg2Data.VeluDeg2Kernel.EqPow02AddAddPow_3MulA_X₀_B.EqPhiXDenom_X₀_0.All_ImpNeS.EqAddCardBrace_12
open Polynomial
open scoped Polynomial.Bivariate


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/DivisionPolynomials.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace ShortWeierstrassCurve

namespace VeluDeg2Data

section FieldTheorems

variable {F : Type*} [Field F] {E : ShortWeierstrassCurve F} (d : VeluDeg2Data E)

/-- The Vélu degree-$2$ kernel data associated to a Vélu degree-$2$ datum. -/
def velu_deg2_kernel : VeluDeg2Kernel E d where
  kernel_point_on_E := by rw [d.root_eq]; simp
  kernel_point_maps_to_zero := by simp [phi_x_denom]
  nonkernel_welldefined := fun x hx => sub_ne_zero.mpr hx
  kernel_order := by simp [Finset.card_singleton]

end FieldTheorems
end VeluDeg2Data
end ShortWeierstrassCurve
