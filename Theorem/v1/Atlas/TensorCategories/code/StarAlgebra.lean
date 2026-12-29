module
public import Theorem.v1.Atlas.TensorCategories.code.GrothendieckRing.Part2
public import Theorem.Category.Atlas.v1.TensorCategories.code.GrothendieckRing
public import Theorem.Category.Atlas.v1.TensorCategories.code.BasedRings
public import Abbrev.v1.Atlas.TensorCategories.code.BasedRings
public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Def.v1.Atlas.TensorCategories.code.StarAlgebra
set_option maxHeartbeats 800000
open Finset Complex MultifusionRingDef


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

attribute [instance] StarAlgWithTrace.instRing StarAlgWithTrace.instAlgebra
  StarAlgWithTrace.instStarRing StarAlgWithTrace.instStarModule


namespace MultifusionRingDef

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : MultifusionRingDef ι)

noncomputable section

public lemma trace_star_mul_eq_sum_normSq' {a : ι → ℂ} :
    R.grTraceC' (R.grMulC' a (R.grStarC' a)) = ∑ i : ι, (Complex.normSq (a i) : ℂ) := by
  simp only [grTraceC', grMulC', grStarC']
  simp_rw [Finset.sum_comm (s := R.I₀)]
  simp_rw [← Finset.mul_sum]
  have cast_sum : ∀ i j, (∑ k ∈ R.I₀, (R.N i j k : ℂ)) =
    ((∑ k ∈ R.I₀, R.N i j k : ℕ) : ℂ) := by
    intros; push_cast; rfl
  simp_rw [cast_sum, R.duality_trace, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_ite, mul_one, mul_zero]
  conv_lhs =>
    arg 2; ext i
    rw [← Equiv.sum_comp R.starEquivC']
  simp only [starEquivC', Equiv.coe_fn_mk, R.star_star]
  simp_rw [sum_ite_eq, mem_univ, if_true]
  congr 1; ext i; rw [mul_conj]

public lemma trace_star_mul_re' {a : ι → ℂ} :
    (R.grTraceC' (R.grMulC' a (R.grStarC' a))).re = ∑ i : ι, Complex.normSq (a i) := by
  rw [trace_star_mul_eq_sum_normSq' R]
  simp [Complex.ofReal_re]

public lemma grStarC'_invol {f : ι → ℂ} :
    R.grStarC' (R.grStarC' f) = f := by
  ext i; simp [grStarC', R.star_star]

public lemma grStarC'_anti_mul {f g : ι → ℂ} :
    R.grStarC' (R.grMulC' f g) = R.grMulC' (R.grStarC' g) (R.grStarC' f) := by
  ext k
  simp only [grStarC', grMulC']
  rw [map_sum]
  simp_rw [map_sum, map_mul, starRingEnd_apply, star_natCast]
  conv_lhs =>
    arg 2; ext i; arg 2; ext j
    rw [R.star_anti i j (R.star k), R.star_star k]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [← Equiv.sum_comp R.starEquivC']
  rw [← Equiv.sum_comp R.starEquivC']
  simp only [starEquivC', Equiv.coe_fn_mk, R.star_star]
  congr 1; ext i; congr 1; ext j; ring

public lemma trace_comm_grC' {a b : ι → ℂ} :
    R.grTraceC' (R.grMulC' a b) = R.grTraceC' (R.grMulC' b a) := by
  simp only [grTraceC', grMulC']
  simp_rw [Finset.sum_comm (s := R.I₀)]
  simp_rw [← Finset.mul_sum]
  have cast_sum : ∀ i j, (∑ k ∈ R.I₀, (R.N i j k : ℂ)) =
    ((∑ k ∈ R.I₀, R.N i j k : ℕ) : ℂ) := by
    intros; push_cast; rfl
  simp_rw [cast_sum, R.duality_trace, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_ite, mul_one, mul_zero]
  conv_lhs =>
    arg 2; ext i
    rw [← Equiv.sum_comp R.starEquivC']
  simp only [starEquivC', Equiv.coe_fn_mk, R.star_star]
  simp_rw [sum_ite_eq, mem_univ, if_true]
  conv_rhs =>
    arg 2; ext i
    rw [← Equiv.sum_comp R.starEquivC']
  simp only [starEquivC', Equiv.coe_fn_mk, R.star_star]
  simp_rw [sum_ite_eq, mem_univ, if_true]
  rw [← Equiv.sum_comp R.starEquivC']
  simp only [starEquivC', Equiv.coe_fn_mk, R.star_star]
  congr 1; ext x; ring

public lemma trace_pos_def_grC' {a : ι → ℂ} (ha : a ≠ 0) :
    0 < (R.grTraceC' (R.grMulC' a (R.grStarC' a))).re := by
  rw [trace_star_mul_re' R]
  apply (Finset.sum_pos_iff_of_nonneg (fun i _ => Complex.normSq_nonneg (a i))).mpr
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  exact ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

/-- Proposition 1.43.4: the complexification of a (multifusion) based ring is canonically a
`*`-algebra: star is involutive, anti-multiplicative, the trace is symmetric, and the Hermitian
form is positive definite. -/
public theorem Proposition_1_43_4 :
    (∀ f : ι → ℂ, R.grStarC' (R.grStarC' f) = f) ∧
    (∀ f g : ι → ℂ, R.grStarC' (R.grMulC' f g) =
      R.grMulC' (R.grStarC' g) (R.grStarC' f)) ∧
    (∀ a b : ι → ℂ, R.grTraceC' (R.grMulC' a b) = R.grTraceC' (R.grMulC' b a)) ∧
    (∀ a : ι → ℂ, a ≠ 0 → 0 < (R.grTraceC' (R.grMulC' a (R.grStarC' a))).re) :=
  ⟨fun f => grStarC'_invol (R := R) (f := f),
    fun f g => grStarC'_anti_mul (R := R) (f := f) (g := g),
    fun a b => trace_comm_grC' (R := R) (a := a) (b := b),
    fun a ha => trace_pos_def_grC' (R := R) (a := a) ha⟩

end
end MultifusionRingDef
