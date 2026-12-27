/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/RiemannRoch.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Def.v1.Atlas.ArithmeticGeometry.code.EffectiveDivisors
public import Lemma.Scheme.Atlas.v1.ArithmeticGeometry.code.EffectiveDivisors
public import Theorem.Scheme.Atlas.v1.ArithmeticGeometry.code.CanonicalDivisors
public import Def.v1.Atlas.ArithmeticGeometry.code.CanonicalDivisors.Part2
public import Class.v1.Atlas.ArithmeticGeometry.code.RiemannRoch

@[expose] public section

open scoped RestrictedProduct

variable {F : Type*} [Field F] {P : Type*} {O : P → ValuationSubring F}


namespace FunctionFieldAdeleRing

variable (k : Type*) [Field k] [Algebra k F]
variable [ConstantField k (O := O)]

/-- The diagonal embedding $k \hookrightarrow \mathbb{A}_F$ sending a constant $c$ to the
constant adele $(c, c, c, \dots)$. -/
noncomputable def diagonalRingHom : k →+* FunctionFieldAdeleRing F P O where
  toFun c := ⟨fun _ => algebraMap k F c, Filter.Eventually.of_forall
    (fun p => ConstantField.algebraMap_mem (k := k) p c)⟩
  map_one' := ext fun _ => map_one (algebraMap k F)
  map_mul' x y := ext fun _ => map_mul (algebraMap k F) x y
  map_zero' := ext fun _ => map_zero (algebraMap k F)
  map_add' x y := ext fun _ => map_add (algebraMap k F) x y

end FunctionFieldAdeleRing
