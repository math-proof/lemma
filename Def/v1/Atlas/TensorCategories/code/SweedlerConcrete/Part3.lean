module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Theorem.v1.Atlas.TensorCategories.code.SweedlerConcrete.Part3


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/SweedlerConcrete.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
variable {k : Type*} [Field k]


namespace SweedlerH4

/-- The standard basis vector `e i` of `SweedlerH4 k`, with coefficient `1` at `i` and `0`
elsewhere. -/
def e (i : Fin 4) : SweedlerH4 k where
  coeff := fun j => if i = j then 1 else 0

/-- The Sweedler generator `g`, identified with the basis vector `e 1`. -/
def gen_g : SweedlerH4 k := e 1

/-- The Sweedler generator `x`, identified with the basis vector `e 2`. -/
def gen_x : SweedlerH4 k := e 2

end SweedlerH4
