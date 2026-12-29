module
public import Theorem.v1.Atlas.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.FrobeniusPerron
public import Def.v1.Atlas.TensorCategories.code.FrobeniusPerron.Part6
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Instance.v1.Atlas.TensorCategories.code.StarAlgebraCorollaries
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open Finset Complex


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebraCorollaries.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/- Corollary 1.43.3: a nonzero idempotent in a finite-dimensional `*`-algebra with trace has
positive real trace. -/
namespace StarAlgWithTrace

variable (B : StarAlgWithTrace)

end StarAlgWithTrace

namespace FusionRing

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

noncomputable section

namespace GrRingOfC

variable {R : FusionRing ι}

/-- Definitional unfolding of the zero coefficient. -/
@[simp] lemma coeff_zero (k : ι) : (0 : GrRingOfC R).coeff k = 0 := rfl

/-- Definitional unfolding of the unit's coefficients. -/
@[simp] lemma coeff_one (k : ι) :
    (1 : GrRingOfC R).coeff k = if k = R.unit then 1 else 0 := rfl

/-- Coefficients distribute over addition. -/
@[simp] lemma coeff_add (a b : GrRingOfC R) (k : ι) :
    (a + b).coeff k = a.coeff k + b.coeff k := rfl

/-- Coefficients commute with negation. -/
@[simp] lemma coeff_neg (a : GrRingOfC R) (k : ι) :
    (-a).coeff k = -a.coeff k := rfl

/-- Coefficients distribute over subtraction. -/
@[simp] lemma coeff_sub (a b : GrRingOfC R) (k : ι) :
    (a - b).coeff k = a.coeff k - b.coeff k := rfl

end GrRingOfC

public theorem assoc_complex {R : FusionRing ι} {i j k l : ι} :
    (univ.sum fun m => (R.N i j m : ℂ) * (R.N m k l : ℂ)) =
      (univ.sum fun m => (R.N j k m : ℂ) * (R.N i m l : ℂ)) := by
  exact_mod_cast R.assoc i j k l

public theorem unit_mul_complex {R : FusionRing ι} {j k : ι} :
    (R.N R.unit j k : ℂ) = if j = k then 1 else 0 := by
  rw [R.unit_mul]; split <;> simp

public theorem mul_unit_complex {R : FusionRing ι} {i k : ι} :
    (R.N i R.unit k : ℂ) = if i = k then 1 else 0 := by
  rw [R.mul_unit]; split <;> simp

public theorem grMulC_one_left
    {R : FusionRing ι} {f : ι → ℂ} :
    R.grMulC (fun k => if k = R.unit then 1 else 0) f = f := by
  funext k; unfold grMulC
  simp_rw [ite_mul, one_mul, zero_mul]
  conv_lhs => arg 2; ext i; rw [show (∑ j, (if i = R.unit then f j * (R.N i j k : ℂ)
    else 0)) = if i = R.unit then ∑ j, f j * (R.N i j k : ℂ) else 0
    from by split <;> simp_all]
  simp_rw [sum_ite_eq', mem_univ, if_true]
  simp_rw [R.unit_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

public theorem grMulC_one_right
    {R : FusionRing ι} {f : ι → ℂ} :
    R.grMulC f (fun k => if k = R.unit then 1 else 0) = f := by
  funext k; unfold grMulC
  simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, if_true, R.mul_unit_complex,
    mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

public theorem inner_sum_eqC
    {R : FusionRing ι} {a b c : ι → ℂ}
    {l i j k : ι} :
    (∑ m : ι, a i * (b j * (c k * ((R.N i j m : ℂ) * (R.N m k l : ℂ))))) =
      (∑ q : ι, a i * (b j * (c k * ((R.N j k q : ℂ) * (R.N i q l : ℂ))))) := by
  simp_rw [← Finset.mul_sum]
  congr 3
  exact assoc_complex (R := R) (i := i) (j := j) (k := k) (l := l)

public theorem grMulC_assoc
    {R : FusionRing ι} {a b c : ι → ℂ} :
    R.grMulC (R.grMulC a b) c = R.grMulC a (R.grMulC b c) := by
  funext l; simp only [grMulC]
  simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  trans (∑ i : ι, ∑ j, ∑ k, ∑ m,
    a i * (b j * (c k * ((R.N i j m : ℂ) * (R.N m k l : ℂ)))))
  · rw [Finset.sum_comm]
    conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
    congr 1; ext i; congr 1; ext j; congr 1; ext k; congr 1; ext m; ring
  · conv_rhs => arg 2; ext _; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
    congr 1; ext i; congr 1; ext j; congr 1; ext k
    exact inner_sum_eqC (R := R) (a := a) (b := b) (c := c) (l := l) (i := i) (j := j) (k := k)

public theorem grMulC_left_distrib
    {R : FusionRing ι} {a b c : ι → ℂ} :
    R.grMulC a (fun k => b k + c k) = fun k => R.grMulC a b k + R.grMulC a c k := by
  funext l; simp only [grMulC]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

public theorem grMulC_right_distrib
    {R : FusionRing ι} {a b c : ι → ℂ} :
    R.grMulC (fun k => a k + b k) c = fun k => R.grMulC a c k + R.grMulC b c k := by
  funext l; simp only [grMulC]
  simp_rw [add_mul, Finset.sum_add_distrib]

public theorem grMulC_zero
    {R : FusionRing ι} {a : ι → ℂ} :
    R.grMulC a (fun _ => 0) = fun _ => 0 := by
  funext l; simp only [grMulC]; simp

public theorem grZeroC_mul
    {R : FusionRing ι} {a : ι → ℂ} :
    R.grMulC (fun _ => 0) a = fun _ => 0 := by
  funext l; simp only [grMulC]; simp

end
end FusionRing
