module
public import Theorem.v1.Atlas.TensorCategories.code.StarAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.FrobeniusPerron
public import Def.v1.Atlas.TensorCategories.code.FrobeniusPerron.Part6
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Instance.Ring.GrRingOfC
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open Finset Complex


@[expose] public section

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

/-- The ring homomorphism `ℂ →+* GrRingOfC R` sending a scalar `c` to the element supported
at the unit with coefficient `c`. -/
def algebraMapRingHom : ℂ →+* GrRingOfC R where
  toFun c := ⟨fun k => if k = R.unit then c else 0⟩
  map_one' := by ext k; simp
  map_mul' x y := by
    ext k
    change (if k = R.unit then x * y else 0) =
         (R.grMulC (fun k => if k = R.unit then x else 0)
                   (fun k => if k = R.unit then y else 0)) k
    unfold grMulC
    rw [Finset.sum_eq_single R.unit]
    · rw [Finset.sum_eq_single R.unit]
      · simp_rw [R.unit_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero]
        split <;> simp_all [mul_comm, eq_comm]
      · intro j _ hj
        simp [hj]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    · intro i _ hi
      simp [hi]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  map_zero' := by ext k; simp
  map_add' x y := by
    ext k; change (if k = R.unit then x + y else 0) =
         (if k = R.unit then x else 0) + (if k = R.unit then y else 0)
    split <;> simp

end GrRingOfC
end
end FusionRing
