/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Divisors.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Def.v1.Atlas.EllipticCurves.code.Divisors.Part4
public import Structure.SmoothProjectiveCurve.Type.Type.FieldFunctionField.FunctionPointFunctionFunctionFieldWithTopInt.All_EqVal_0.All_EqVal_10.All_Eq_AddValS.All_Le_Val_Add.All_ImpNeS.All_Any_AndNe_0EqVal
@[expose] public section
open Finsupp


variable {P : Type*}
/-- A morphism `C → ℙ¹` from a smooth projective curve, recorded via a chosen
function `f`, its degree, and the (finite) fiber over each point of `ℙ¹`. The
`uniformizerComp Q` represents the uniformizer at `Q ∈ ℙ¹` pulled back to a
function on `C`. -/
structure MorphismToP1 (C : SmoothProjectiveCurve) where
  f : C.FunctionField
  f_ne_zero : f ≠ 0
  deg : ℤ
  deg_pos : 0 < deg
  P1Point : Type*
  uniformizerComp : P1Point → C.FunctionField
  uniformizerComp_ne_zero : ∀ Q, uniformizerComp Q ≠ 0
  fiber : P1Point → Finset C.Point
  mem_fiber_iff : ∀ Q (P : C.Point),
    P ∈ fiber Q ↔ (0 : WithTop ℤ) < C.val P (uniformizerComp Q)
