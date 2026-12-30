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
public import Def.v1.Atlas.EllipticCurves.code.DivisionPolynomials.Part5
public import Structure.ShortWeierstrassCurve.VeluDeg2Data.VeluDeg2Isogeny.All_ImpEqS.EqMax_NatDegreeSubXCX₀_2.NeSubMulS.VeluDeg2Kernel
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

/-- The Vélu degree-$2$ isogeny constructed from a Vélu datum. -/
def velu_deg2_isogeny : VeluDeg2Isogeny E d where
  phi_maps_points := fun x y hcurve => by
    rw [show y ^ 2 = (x - d.x₀) * (x ^ 2 + d.x₀ * x + d.x₀ ^ 2 + E.A) by
      rw [hcurve]; linear_combination d.root_eq, mul_left_comm]
    congr 1
    symm
    simp only [t, w, A', B']
    linear_combination (x - d.x₀) ^ 3 * d.root_eq
  degree_eq_two := by
    have h1 : (C d.x₀ * X : F[X]).natDegree ≤ 1 := by
      calc (C d.x₀ * X : F[X]).natDegree
          ≤ (C d.x₀ : F[X]).natDegree + X.natDegree := natDegree_mul_le
        _ = 0 + 1 := by simp [natDegree_C, natDegree_X]
        _ = 1 := by omega
    have h2 : (X ^ 2 - C d.x₀ * X : F[X]).natDegree = 2 := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · rw [natDegree_pow, natDegree_X]
      · rw [natDegree_pow, natDegree_X]; omega
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, h2]; omega), h2, natDegree_X_sub_C]
    decide
  is_separable := by
    have hw :
      Polynomial.derivative (X ^ 2 - C d.x₀ * X + C d.t : F[X]) * (X - C d.x₀) -
      (X ^ 2 - C d.x₀ * X + C d.t) * Polynomial.derivative (X - C d.x₀) =
      (X - C d.x₀) ^ 2 - C d.t := by
      simp only [derivative_sub, derivative_add, derivative_pow, derivative_mul, derivative_C,
        derivative_X, map_ofNat, Nat.cast_ofNat, mul_one, zero_mul, sub_zero, zero_add]
      ring
    rw [hw]
    have h2 : ((X - C d.x₀ : F[X]) ^ 2).natDegree = 2 := by
      rw [natDegree_pow, natDegree_X_sub_C]
    have h4 : (C d.t : F[X]).natDegree < ((X - C d.x₀ : F[X]) ^ 2).natDegree := by
      rw [h2, natDegree_C]; omega
    have h6 : ((X - C d.x₀ : F[X]) ^ 2 - C d.t).natDegree = 2 :=
      (natDegree_sub_eq_left_of_natDegree_lt h4).trans h2
    intro h
    rw [h] at h6; simp at h6
  kernel := d.velu_deg2_kernel

end FieldTheorems
end VeluDeg2Data
end ShortWeierstrassCurve
