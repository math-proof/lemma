module
public import Theorem.v1.Atlas.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.BasedRings
public import Abbrev.v1.Atlas.TensorCategories.code.BasedRings
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Theorem.v1.Atlas.TensorCategories.code.MfStarAlgebra
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open Finset Complex


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/MfStarAlgebra.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace MultifusionRingDef

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : MultifusionRingDef ι)

noncomputable section

namespace MfGrRingOfC

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {R : MultifusionRingDef ι}

private lemma sum_ite_mem_eq_mf' (S : Finset ι) (g : ι → ℂ) :
    (∑ i : ι, if i ∈ S then g i else 0) = ∑ i ∈ S, g i := by
  rw [← Finset.sum_filter]; congr 1; ext x; simp

private lemma mfGrMulC_assoc_mf' (R : MultifusionRingDef ι) (a b c : ι → ℂ) :
    R.mfGrMulC (R.mfGrMulC a b) c = R.mfGrMulC a (R.mfGrMulC b c) := by
  funext l; simp only [MultifusionRingDef.mfGrMulC]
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
    simp_rw [← Finset.mul_sum]
    congr 3
    exact_mod_cast R.assoc i j k l

private lemma mfGrMulC_one_left_mf' (R : MultifusionRingDef ι) (f : ι → ℂ) :
    R.mfGrMulC (fun k => if k ∈ R.I₀ then 1 else 0) f = f := by
  funext k; unfold MultifusionRingDef.mfGrMulC
  simp_rw [ite_mul, one_mul, zero_mul]
  conv_lhs =>
    arg 2; ext i
    rw [show (∑ j, (if i ∈ R.I₀ then f j * (R.N i j k : ℂ) else 0)) =
      if i ∈ R.I₀ then ∑ j, f j * (R.N i j k : ℂ) else 0
      from by split_ifs <;> simp_all]
  rw [sum_ite_mem_eq_mf' R.I₀]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hleft : ∀ j : ι, (∑ s ∈ R.I₀, (R.N s j k : ℂ)) = if j = k then 1 else 0 := by
    intro j; exact_mod_cast R.sum_I₀_mul_left j k
  simp_rw [hleft, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma mfGrMulC_one_right_mf' (R : MultifusionRingDef ι) (f : ι → ℂ) :
    R.mfGrMulC f (fun k => if k ∈ R.I₀ then 1 else 0) = f := by
  funext k; unfold MultifusionRingDef.mfGrMulC
  simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  conv_lhs =>
    arg 2; ext i; arg 2; ext j
    rw [show (if j ∈ R.I₀ then f i * (R.N i j k : ℂ) else 0) =
      f i * (if j ∈ R.I₀ then (R.N i j k : ℂ) else 0)
      from by split_ifs <;> simp]
  simp_rw [← Finset.mul_sum, sum_ite_mem_eq_mf' R.I₀]
  have hright : ∀ i : ι, (∑ s ∈ R.I₀, (R.N i s k : ℂ)) = if i = k then 1 else 0 := by
    intro i; exact_mod_cast R.sum_I₀_mul_right i k
  simp_rw [hright, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma mfGrMulC_left_distrib_mf' (R : MultifusionRingDef ι) (a b c : ι → ℂ) :
    R.mfGrMulC a (fun k => b k + c k) = fun k => R.mfGrMulC a b k + R.mfGrMulC a c k := by
  funext l; simp only [MultifusionRingDef.mfGrMulC]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib]

private lemma mfGrMulC_right_distrib_mf' (R : MultifusionRingDef ι) (a b c : ι → ℂ) :
    R.mfGrMulC (fun k => a k + b k) c = fun k => R.mfGrMulC a c k + R.mfGrMulC b c k := by
  funext l; simp only [MultifusionRingDef.mfGrMulC]
  simp_rw [add_mul, Finset.sum_add_distrib]

private lemma mfGrMulC_zero_mf' (R : MultifusionRingDef ι) (a : ι → ℂ) :
    R.mfGrMulC a (fun _ => 0) = fun _ => 0 := by
  funext l; simp only [MultifusionRingDef.mfGrMulC]; simp

private lemma mfZeroC_mul_mf' (R : MultifusionRingDef ι) (a : ι → ℂ) :
    R.mfGrMulC (fun _ => 0) a = fun _ => 0 := by
  funext l; simp only [MultifusionRingDef.mfGrMulC]; simp

/-- The complexified Grothendieck ring of a multifusion ring is a (noncommutative) ring. -/
noncomputable instance instRing : Ring (MfGrRingOfC R) where
  add_assoc a b c := by ext k; simp [add_assoc]
  zero_add a := by ext k; simp
  add_zero a := by ext k; simp
  nsmul := fun n a => ⟨fun k => n • a.coeff k⟩
  nsmul_zero a := by ext k; change (0 : ℕ) • a.coeff k = 0; simp
  nsmul_succ n a := by ext k; change (n + 1) • a.coeff k = n • a.coeff k + a.coeff k; simp [succ_nsmul]; ring
  add_comm a b := by ext k; simp [add_comm]
  mul_assoc a b c := by
    ext k
    show (R.mfGrMulC (R.mfGrMulC a.coeff b.coeff) c.coeff) k =
         (R.mfGrMulC a.coeff (R.mfGrMulC b.coeff c.coeff)) k
    rw [mfGrMulC_assoc_mf']
  one_mul a := by
    ext k
    show (R.mfGrMulC (fun k => if k ∈ R.I₀ then 1 else 0) a.coeff) k = a.coeff k
    rw [mfGrMulC_one_left_mf']
  mul_one a := by
    ext k
    show (R.mfGrMulC a.coeff (fun k => if k ∈ R.I₀ then 1 else 0)) k = a.coeff k
    rw [mfGrMulC_one_right_mf']
  left_distrib a b c := by
    ext k
    show (R.mfGrMulC a.coeff (fun k => b.coeff k + c.coeff k)) k =
         (R.mfGrMulC a.coeff b.coeff) k + (R.mfGrMulC a.coeff c.coeff) k
    rw [mfGrMulC_left_distrib_mf']
  right_distrib a b c := by
    ext k
    show (R.mfGrMulC (fun k => a.coeff k + b.coeff k) c.coeff) k =
         (R.mfGrMulC a.coeff c.coeff) k + (R.mfGrMulC b.coeff c.coeff) k
    rw [mfGrMulC_right_distrib_mf']
  zero_mul a := by
    ext k
    show (R.mfGrMulC (fun _ => 0) a.coeff) k = 0
    rw [mfZeroC_mul_mf']
  mul_zero a := by
    ext k
    show (R.mfGrMulC a.coeff (fun _ => 0)) k = 0
    rw [mfGrMulC_zero_mf']
  neg_add_cancel a := by ext k; simp
  sub_eq_add_neg a b := by ext k; simp [sub_eq_add_neg]
  zsmul := fun n a => ⟨fun k => n • a.coeff k⟩
  zsmul_zero' a := by ext k; change (0 : ℤ) • a.coeff k = 0; simp
  zsmul_succ' n a := by
    ext k
    change ((n : ℤ) + 1) • a.coeff k = (n : ℤ) • a.coeff k + a.coeff k
    rw [add_zsmul]; simp [one_zsmul]
  zsmul_neg' n a := by
    ext k
    show Int.negSucc n • a.coeff k = -((↑(n + 1) : ℤ) • a.coeff k)
    simp [Int.negSucc_eq, Nat.cast_succ]
    ring
  natCast := fun m => ⟨fun k => if k ∈ R.I₀ then (m : ℂ) else 0⟩
  natCast_zero := by ext k; simp
  natCast_succ m := by
    ext k; show (if k ∈ R.I₀ then (↑(m + 1) : ℂ) else 0) =
      (if k ∈ R.I₀ then (m : ℂ) else 0) + (if k ∈ R.I₀ then 1 else 0)
    split <;> simp
  intCast := fun m => ⟨fun k => if k ∈ R.I₀ then (m : ℂ) else 0⟩
  intCast_ofNat m := by
    ext k
    show (if k ∈ R.I₀ then (Int.ofNat m : ℂ) else 0) =
         (if k ∈ R.I₀ then (m : ℂ) else 0)
    simp [Int.cast_natCast]
  intCast_negSucc m := by
    ext k
    show (if k ∈ R.I₀ then (Int.negSucc m : ℂ) else 0) =
         -(if k ∈ R.I₀ then ((m + 1 : ℕ) : ℂ) else 0)
    split
    · simp [Int.negSucc_eq]
    · simp

end MfGrRingOfC
end
end MultifusionRingDef
