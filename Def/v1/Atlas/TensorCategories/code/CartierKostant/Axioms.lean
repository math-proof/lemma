/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/CartierKostant/Axioms.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Theorem.v1.Atlas.TensorCategories.code.HopfAlgebra.Part3
public import Theorem.Category.Atlas.v1.TensorCategories.code.HopfAlgebra
public import Theorem.Category.Atlas.v1.TensorCategories.code.CoradicalFiltration
public import Def.v1.Atlas.TensorCategories.code.CoradicalFiltration.Part8
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import Mathlib.RingTheory.Coalgebra.Hom
public import Mathlib.RingTheory.Smooth.Basic
public import Class.v1.Atlas.TensorCategories.code.CartierKostant.Axioms

@[expose] public section

set_option maxHeartbeats 800000

open Coalgebra HopfAlgebra
open scoped TensorProduct

universe u v


/-- An element `x` of a bialgebra `H` is primitive if `Δ x = x ⊗ 1 + 1 ⊗ x`. -/
def HopfAlgebra.IsPrimitive {R : Type u} {H : Type v}
    [CommRing R] [Ring H] [Bialgebra R H] (x : H) : Prop :=
  Coalgebra.comul (R := R) x = x ⊗ₜ 1 + 1 ⊗ₜ x

/-- The submodule of primitive elements of a bialgebra `H` over `R`. -/
def HopfAlgebra.primitiveElements {R : Type u} {H : Type v}
    [CommRing R] [Ring H] [Bialgebra R H] : Submodule R H where
  carrier := {x : H | HopfAlgebra.IsPrimitive (R := R) x}
  add_mem' {x y} (hx : HopfAlgebra.IsPrimitive x) (hy : HopfAlgebra.IsPrimitive y) := by
    show HopfAlgebra.IsPrimitive (R := R) (x + y)
    unfold HopfAlgebra.IsPrimitive at *
    rw [map_add, hx, hy, TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  zero_mem' := by
    show HopfAlgebra.IsPrimitive (R := R) 0
    simp [HopfAlgebra.IsPrimitive, TensorProduct.zero_tmul, TensorProduct.tmul_zero]
  smul_mem' r x (hx : HopfAlgebra.IsPrimitive x) := by
    show HopfAlgebra.IsPrimitive (R := R) (r • x)
    unfold HopfAlgebra.IsPrimitive at *
    rw [LinearMap.map_smul, hx]
    simp [TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add]

