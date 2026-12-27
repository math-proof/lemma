/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/HopfAlgebraExamples.lean -/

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
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Def.v1.Atlas.TensorCategories.code.HopfAlgebraExamples
public import Class.TaftAlgebra.Type.Field.Type.Ring.HopfAlgebra

@[expose] public section

set_option maxHeartbeats 800000

open Coalgebra HopfAlgebra
open scoped TensorProduct

universe u v w


namespace TaftAlgebra

variable {k : Type u} [Field k] {A : Type v} [Ring A] [HopfAlgebra k A]
  [h : TaftAlgebra k A]

/-- The proposition that the Taft algebra is pointed as a coalgebra. -/
def isPointed_statement : Prop :=
  Submodule.IsPointedCoalgebra (R := k) (C := A)

end TaftAlgebra
