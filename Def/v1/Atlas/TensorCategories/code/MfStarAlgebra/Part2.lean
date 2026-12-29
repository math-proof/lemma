module
public import Theorem.v1.Atlas.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.BasedRings
public import Abbrev.v1.Atlas.TensorCategories.code.BasedRings
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Instance.v1.Atlas.TensorCategories.code.MfStarAlgebra.Part2
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open Finset Complex


@[expose] public section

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

/-- The ring homomorphism `ℂ →+* MfGrRingOfC R` sending `c` to the constant `c` on `R.I₀`. -/
noncomputable def algebraMapRingHom : ℂ →+* MfGrRingOfC R where
  toFun c := ⟨fun k => if k ∈ R.I₀ then c else 0⟩
  map_one' := by ext k; simp [MultifusionRingDef.mfOneC]
  map_mul' x y := by
    ext k
    change (if k ∈ R.I₀ then x * y else 0) =
         (R.mfGrMulC (fun k => if k ∈ R.I₀ then x else 0)
                   (fun k => if k ∈ R.I₀ then y else 0)) k
    unfold mfGrMulC
    dsimp only
    have hsum : ∀ j : ι, (∑ i ∈ R.I₀, (R.N i j k : ℂ)) = if j = k then 1 else 0 := by
      intro j
      exact_mod_cast R.sum_I₀_mul_left j k
    have hterm : ∀ i j : ι,
        (if i ∈ R.I₀ then x else 0) * (if j ∈ R.I₀ then y else 0) * (R.N i j k : ℂ) =
          if j ∈ R.I₀ then if i ∈ R.I₀ then (x * y) * (R.N i j k : ℂ) else 0 else 0 := by
      intro i j
      by_cases hi : i ∈ R.I₀ <;> by_cases hj : j ∈ R.I₀ <;>
        simp [hi, hj, mul_assoc, mul_comm, mul_left_comm]
    simp_rw [hterm]
    simp_rw [Finset.sum_ite_mem_eq R.I₀]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_mem_eq R.I₀]
    simp_rw [← Finset.mul_sum]
    simp_rw [hsum]
    by_cases hk : k ∈ R.I₀ <;> simp [hk]
  map_zero' := by ext k; simp
  map_add' x y := by
    ext k; change (if k ∈ R.I₀ then x + y else 0) =
         (if k ∈ R.I₀ then x else 0) + (if k ∈ R.I₀ then y else 0)
    split <;> simp

end MfGrRingOfC
end
end MultifusionRingDef
