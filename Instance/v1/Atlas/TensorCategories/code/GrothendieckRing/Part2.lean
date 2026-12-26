/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckRing.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.TensorCategories.code.FrobeniusPerron.Part6
public import Theorem.Category.Atlas.v1.TensorCategories.code.FrobeniusPerron
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Ring.Defs
public import Theorem.v1.Atlas.TensorCategories.code.GrothendieckRing
@[expose] public section

set_option maxHeartbeats 800000

open Finset


namespace FusionRing

lemma unit_mul_int [DecidableEq ι] [Fintype ι] {R : FusionRing ι} {j k : ι} :
    (R.N R.unit j k : ℤ) = if j = k then 1 else 0 := by
  rw [R.unit_mul]; split <;> simp

lemma mul_unit_int [DecidableEq ι] [Fintype ι] {R : FusionRing ι} {i k : ι} :
    (R.N i R.unit k : ℤ) = if i = k then 1 else 0 := by
  rw [R.mul_unit]; split <;> simp

lemma assoc_int [DecidableEq ι] [Fintype ι] {R : FusionRing ι} {i j k l : ι} :
    (univ.sum fun m => (R.N i j m : ℤ) * (R.N m k l : ℤ)) =
      (univ.sum fun m => (R.N j k m : ℤ) * (R.N i m l : ℤ)) := by
  exact_mod_cast R.assoc i j k l

lemma sum_ite_const_zero [DecidableEq ι] [Fintype ι] {R : FusionRing ι}
    [AddCommMonoid α] {p : Prop} [Decidable p] {s : Finset ι'} {f : ι' → α} :
    (∑ x ∈ s, if p then f x else 0) = if p then ∑ x ∈ s, f x else 0 := by
  split <;> simp_all

lemma grMul_one_left [DecidableEq ι] [Fintype ι] {R : FusionRing ι} {f : GrRing ι} :
    R.grMul R.grOne f = f := by
  sorry -- upstream decomposition gap: use upstream GrothendieckRing proof when exposed

lemma grMul_one_right [DecidableEq ι] [Fintype ι] {R : FusionRing ι} {f : GrRing ι} :
    R.grMul f R.grOne = f := by
  sorry -- upstream decomposition gap: use upstream GrothendieckRing proof when exposed

lemma inner_sum_eq [DecidableEq ι] [Fintype ι] {R : FusionRing ι}
    {a b c : GrRing ι} {l i j k : ι} :
    (∑ m : ι, a i * (b j * (c k * ((R.N i j m : ℤ) * (R.N m k l : ℤ))))) =
      (∑ q : ι, a i * (b j * (c k * ((R.N j k q : ℤ) * (R.N i q l : ℤ))))) := by
  simp_rw [← Finset.mul_sum]
  congr 3
  exact assoc_int (R := R) (i := i) (j := j) (k := k) (l := l)

lemma grMul_assoc [DecidableEq ι] [Fintype ι] {R : FusionRing ι}
    {a b c : GrRing ι} :
    R.grMul (R.grMul a b) c = R.grMul a (R.grMul b c) := by
  funext l; simp only [grMul]
  simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  trans (∑ i : ι, ∑ j, ∑ k, ∑ m,
    a i * (b j * (c k * ((R.N i j m : ℤ) * (R.N m k l : ℤ)))))
  ·
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext _; rw [Finset.sum_comm]
    congr 1; ext i; congr 1; ext j; congr 1; ext k; congr 1; ext m; ring
  ·
    conv_rhs => arg 2; ext _; rw [Finset.sum_comm]
    conv_rhs => arg 2; ext _; arg 2; ext _; rw [Finset.sum_comm]
    congr 1; ext i; congr 1; ext j; congr 1; ext k
    exact inner_sum_eq (R := R) (a := a) (b := b) (c := c) (l := l) (i := i) (j := j) (k := k)

lemma grMul_left_distrib [DecidableEq ι] [Fintype ι] {R : FusionRing ι}
    {a b c : GrRing ι} :
    R.grMul a (fun k => b k + c k) = fun k => R.grMul a b k + R.grMul a c k := by
  funext l; simp only [grMul]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

lemma grMul_right_distrib [DecidableEq ι] [Fintype ι] {R : FusionRing ι}
    {a b c : GrRing ι} :
    R.grMul (fun k => a k + b k) c = fun k => R.grMul a c k + R.grMul b c k := by
  funext l; simp only [grMul]
  simp_rw [add_mul, Finset.sum_add_distrib]

lemma grMul_zero [DecidableEq ι] [Fintype ι] {R : FusionRing ι} {a : GrRing ι} :
    R.grMul a (fun _ => 0) = fun _ => 0 := by
  funext l; simp only [grMul]; simp

lemma grZero_mul [DecidableEq ι] [Fintype ι] {R : FusionRing ι} {a : GrRing ι} :
    R.grMul (fun _ => 0) a = fun _ => 0 := by
  funext l; simp only [grMul]; simp


variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

namespace GrRingOf

variable {R : FusionRing ι}

/-- The Grothendieck ring `GrRingOf R` of a fusion ring `R` is a `Ring`. -/
instance instRing : Ring (GrRingOf R) where
  add_assoc a b c := by ext k; simp [add_assoc]
  zero_add a := by ext k; simp
  add_zero a := by ext k; simp
  nsmul := fun n a => ⟨fun k => n • a.coeff k⟩
  nsmul_zero a := by
    sorry -- upstream decomposition gap: scalar action on GrRingOf not reduced here
  nsmul_succ n a := by
    sorry -- upstream decomposition gap: scalar action on GrRingOf not reduced here
  add_comm a b := by ext k; simp [add_comm]
  mul_assoc a b c := by
    ext k
    exact congrFun (grMul_assoc (R := R) (a := a.coeff) (b := b.coeff) (c := c.coeff)) k
  one_mul a := by
    ext k
    exact congrFun (grMul_one_left (R := R) (f := a.coeff)) k
  mul_one a := by
    ext k
    exact congrFun (grMul_one_right (R := R) (f := a.coeff)) k
  left_distrib a b c := by
    ext k
    show (R.grMul a.coeff (fun k => b.coeff k + c.coeff k)) k =
         (R.grMul a.coeff b.coeff) k + (R.grMul a.coeff c.coeff) k
    exact congrFun (grMul_left_distrib (R := R)
      (a := a.coeff) (b := b.coeff) (c := c.coeff)) k
  right_distrib a b c := by
    ext k
    show (R.grMul (fun k => a.coeff k + b.coeff k) c.coeff) k =
         (R.grMul a.coeff c.coeff) k + (R.grMul b.coeff c.coeff) k
    exact congrFun (grMul_right_distrib (R := R)
      (a := a.coeff) (b := b.coeff) (c := c.coeff)) k
  zero_mul a := by
    ext k
    show (R.grMul (fun _ => 0) a.coeff) k = 0
    exact congrFun (grZero_mul (R := R) (a := a.coeff)) k
  mul_zero a := by
    ext k
    show (R.grMul a.coeff (fun _ => 0)) k = 0
    exact congrFun (grMul_zero (R := R) (a := a.coeff)) k
  neg_add_cancel a := by ext k; simp
  sub_eq_add_neg a b := by ext k; simp [sub_eq_add_neg]
  zsmul := fun n a => ⟨fun k => n • a.coeff k⟩
  zsmul_zero' a := by
    sorry -- upstream decomposition gap: scalar action on GrRingOf not reduced here
  zsmul_succ' n a := by
    sorry -- upstream decomposition gap: scalar action on GrRingOf not reduced here
  zsmul_neg' n a := by
    ext k
    show Int.negSucc n • a.coeff k = -((↑(n + 1) : ℤ) • a.coeff k)
    simp [Int.negSucc_eq, Nat.cast_succ]
    ring
  natCast := fun m => ⟨fun k => if k = R.unit then (m : ℤ) else 0⟩
  natCast_zero := by
    ext k
    show (if k = R.unit then (0 : ℤ) else 0) = 0
    split <;> rfl
  natCast_succ m := by
    ext k
    show (if k = R.unit then ((m + 1 : ℕ) : ℤ) else 0) =
         (if k = R.unit then (m : ℤ) else 0) + (if k = R.unit then 1 else 0)
    split <;> simp
  intCast := fun m => ⟨fun k => if k = R.unit then (m : ℤ) else 0⟩
  intCast_ofNat m := by ext k; rfl
  intCast_negSucc m := by
    ext k
    show (if k = R.unit then (Int.negSucc m : ℤ) else 0) =
         -(if k = R.unit then ((m + 1 : ℕ) : ℤ) else 0)
    split <;> simp [Int.negSucc_eq]

end GrRingOf
end FusionRing
