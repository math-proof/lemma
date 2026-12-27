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

end FusionRing
