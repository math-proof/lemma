module
import all Def.v1.Atlas.ArithmeticGeometry.code.EllipticCurves.Part5
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.LinearAlgebra.Lagrange
public import Instance.v1.Atlas.ArithmeticGeometry.code.CompleteVarieties
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.CompleteVarieties
public import Lemma.Scheme.Atlas.v1.ArithmeticGeometry.code.RationalLineCriterion
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.ProjectiveComplete
public import Def.v1.Atlas.ArithmeticGeometry.code.RationalLineCriterion
public import Structure.v1.Atlas.ArithmeticGeometry.code.ProjectiveComplete
public import Def.v1.Atlas.ArithmeticGeometry.code.EllipticCurves.Part5


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/EllipticCurves.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
universe u

attribute [instance] IsAlgebraicGroup.toIsTopologicalGroup

open WeierstrassCurve


namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (A B : R)

section Theorem_23_16

namespace WeierstrassCurve.Affine.Point

variable {F : Type*} [Field F] {W : WeierstrassCurve.Affine F} [DecidableEq F]

namespace WeierstrassCurve

section ShortNFAut

variable {F : Type*} [Field F] {W : WeierstrassCurve F} [W.IsShortNF]

lemma VariableChange.u_inv_ne_zero (C : VariableChange F) : (↑C.u⁻¹ : F) ≠ 0 := by
  simp only [Units.val_inv_eq_inv_val, ne_eq, inv_eq_zero]; exact Units.ne_zero C.u

lemma aut_s_eq_zero {C : VariableChange F} (hC : C • W = W) (h2 : (2 : F) ≠ 0) :
    C.s = 0 := by
  have ha1 : (C • W).a₁ = W.a₁ := by rw [hC]
  rw [variableChange_a₁, IsShortNF.a₁ (W := W)] at ha1
  simp only [zero_add] at ha1
  cases mul_eq_zero.mp ha1 with
  | inl h => exact absurd h (VariableChange.u_inv_ne_zero C)
  | inr h => exact mul_left_cancel₀ h2 (h.trans (mul_zero 2).symm)

lemma aut_r_eq_zero {C : VariableChange F} (hC : C • W = W)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) : C.r = 0 := by
  have ha2 : (C • W).a₂ = W.a₂ := by rw [hC]
  rw [variableChange_a₂, IsShortNF.a₁ (W := W), IsShortNF.a₂ (W := W)] at ha2
  simp only [aut_s_eq_zero hC h2, mul_zero, sub_zero, sq, zero_add] at ha2
  rcases mul_eq_zero.mp ha2 with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact absurd h' (VariableChange.u_inv_ne_zero C)
    · exact absurd h' (VariableChange.u_inv_ne_zero C)
  · exact mul_left_cancel₀ h3 (h.trans (mul_zero 3).symm)

lemma aut_t_eq_zero {C : VariableChange F} (hC : C • W = W)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) : C.t = 0 := by
  have ha3 : (C • W).a₃ = W.a₃ := by rw [hC]
  rw [variableChange_a₃, IsShortNF.a₁ (W := W), IsShortNF.a₃ (W := W)] at ha3
  simp only [aut_r_eq_zero hC h2 h3, zero_mul, zero_add] at ha3
  cases mul_eq_zero.mp ha3 with
  | inl h => exact absurd h (pow_ne_zero 3 (VariableChange.u_inv_ne_zero C))
  | inr h => exact mul_left_cancel₀ h2 (h.trans (mul_zero 2).symm)

lemma aut_u_inv_pow4_mul_a₄ {C : VariableChange F} (hC : C • W = W)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (↑C.u⁻¹ : F) ^ 4 * W.a₄ = W.a₄ := by
  have ha4 : (C • W).a₄ = W.a₄ := by rw [hC]
  rw [variableChange_a₄] at ha4
  simp only [IsShortNF.a₁ (W := W), IsShortNF.a₂ (W := W), IsShortNF.a₃ (W := W),
    aut_s_eq_zero hC h2, aut_r_eq_zero hC h2 h3, aut_t_eq_zero hC h2 h3] at ha4
  ring_nf at ha4 ⊢; exact ha4

lemma aut_u_inv_pow6_mul_a₆ {C : VariableChange F} (hC : C • W = W)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (↑C.u⁻¹ : F) ^ 6 * W.a₆ = W.a₆ := by
  have ha6 : (C • W).a₆ = W.a₆ := by rw [hC]
  rw [variableChange_a₆] at ha6
  simp only [IsShortNF.a₁ (W := W), IsShortNF.a₂ (W := W), IsShortNF.a₃ (W := W),
    aut_r_eq_zero hC h2 h3, aut_t_eq_zero hC h2 h3] at ha6
  ring_nf at ha6 ⊢; exact ha6

lemma a₄_ne_zero_or_a₆_ne_zero [W.IsElliptic] : W.a₄ ≠ 0 ∨ W.a₆ ≠ 0 := by
  by_contra h
  push Not at h
  exact W.isUnit_Δ.ne_zero (by
    simp only [Δ, b₂, b₄, b₆, b₈,
      IsShortNF.a₁ (W := W), IsShortNF.a₂ (W := W), IsShortNF.a₃ (W := W), h.1, h.2]; ring)

lemma aut_u_inv_pow4_eq_one {C : VariableChange F} (hC : C • W = W)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (ha4 : W.a₄ ≠ 0) :
    (↑C.u⁻¹ : F) ^ 4 = 1 := by
  have h := aut_u_inv_pow4_mul_a₄ hC h2 h3
  rwa [← sub_eq_zero, ← sub_one_mul, mul_eq_zero, sub_eq_zero, or_iff_left ha4] at h

lemma aut_u_inv_pow6_eq_one {C : VariableChange F} (hC : C • W = W)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (ha6 : W.a₆ ≠ 0) :
    (↑C.u⁻¹ : F) ^ 6 = 1 := by
  have h := aut_u_inv_pow6_mul_a₆ hC h2 h3
  rwa [← sub_eq_zero, ← sub_one_mul, mul_eq_zero, sub_eq_zero, or_iff_left ha6] at h

lemma u_pow_eq_one_of_inv_val_pow_eq_one {C : VariableChange F} {n : ℕ}
    (h : (↑C.u⁻¹ : F) ^ n = 1) : C.u ^ n = 1 := by
  rw [Units.val_inv_eq_inv_val, inv_pow, inv_eq_one] at h
  exact Units.val_injective (by rw [Units.val_pow_eq_pow_val]; simpa using h)

end ShortNFAut

section Theorem26_11

variable {F : Type*} [Field F] {W : WeierstrassCurve F} [W.IsShortNF] [W.IsElliptic]

lemma autGroup_u_pow_twelve {C : VariableChange F} (hC : C ∈ autGroup F W)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) : C.u ^ 12 = 1 := by
  rcases a₄_ne_zero_or_a₆_ne_zero (W := W) with ha4 | ha6
  · have h4 := u_pow_eq_one_of_inv_val_pow_eq_one (aut_u_inv_pow4_eq_one hC h2 h3 ha4)
    have : C.u ^ 12 = (C.u ^ 4) ^ 3 := by group
    rw [this, h4, one_pow]
  · have h6 := u_pow_eq_one_of_inv_val_pow_eq_one (aut_u_inv_pow6_eq_one hC h2 h3 ha6)
    have : C.u ^ 12 = (C.u ^ 6) ^ 2 := by group
    rw [this, h6, one_pow]

end Theorem26_11
end WeierstrassCurve
end WeierstrassCurve.Affine.Point
end Theorem_23_16
end WeierstrassCurve
