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
public import Instance.v1.Atlas.TensorCategories.code.StarAlgebra
set_option maxHeartbeats 800000
open Finset Complex


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/StarAlgebra.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

attribute [instance] StarAlgWithTrace.instRing StarAlgWithTrace.instAlgebra
  StarAlgWithTrace.instStarRing StarAlgWithTrace.instStarModule


namespace FusionRing

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : FusionRing ι)

/-- The duality map `star : ι → ι` packaged as an `Equiv` using its involutivity. -/
def starEquivC : ι ≃ ι where
  toFun := R.star
  invFun := R.star
  left_inv := R.star_star
  right_inv := R.star_star

noncomputable section

/-- The complex-coefficient multiplication on the Grothendieck ring of a fusion ring,
expanded against the structure constants `N i j k`. -/
def grMulC (f g : ι → ℂ) : ι → ℂ :=
  fun k => ∑ i, ∑ j, f i * g j * (R.N i j k : ℂ)

/-- The complex-coefficient star on `ι → ℂ`: complex-conjugate the coefficient and dualise the
index via `R.star`. -/
def grStarC (f : ι → ℂ) : ι → ℂ :=
  fun i => starRingEnd ℂ (f (R.star i))

/-- The trace on `ι → ℂ`: take the coefficient at the unit basis vector. -/
def grTraceC (f : ι → ℂ) : ℂ := f R.unit

end
end FusionRing

namespace MultifusionRingDef

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (R : MultifusionRingDef ι)

/-- The duality map on indices of a multifusion ring, packaged as an `Equiv`. -/
def starEquivC' : ι ≃ ι where
  toFun := R.star
  invFun := R.star
  left_inv := R.star_star
  right_inv := R.star_star

noncomputable section

/-- Multiplication on the complexified multifusion ring, expanded against structure constants. -/
def grMulC' (f g : ι → ℂ) : ι → ℂ :=
  fun k => ∑ i, ∑ j, f i * g j * (R.N i j k : ℂ)

/-- The star map on the complexified multifusion ring: conjugate the coefficient and dualise
the index. -/
def grStarC' (f : ι → ℂ) : ι → ℂ :=
  fun i => starRingEnd ℂ (f (R.star i))

/-- The trace on the complexified multifusion ring: sum coefficients over the indecomposable
units `I₀`. -/
def grTraceC' (f : ι → ℂ) : ℂ :=
  ∑ k ∈ R.I₀, f k

end
end MultifusionRingDef

namespace StarAlgWithTrace

export FusionRing (starEquivC grMulC grStarC grTraceC)
export MultifusionRingDef (starEquivC' grMulC' grStarC' grTraceC')

end StarAlgWithTrace
