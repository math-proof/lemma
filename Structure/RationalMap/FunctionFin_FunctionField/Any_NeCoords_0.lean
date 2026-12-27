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
public import Structure.MorphismToP1.FunctionField.Ne_0.Int.Lt0Deg.Type.FunctionP1PointFunctionField.All_NeUniformizerComp_0.FunctionP1PointFinsetPoint.All_IffIn_Fiber_Lt0Val
@[expose] public section
open Finsupp


variable {P : Type*}
/-- The degree of a morphism `φ : C → ℙ¹` equals the sum, over the points `P` in
the fiber over `Q`, of the valuation `v_P(uniformizerComp Q)`. This is the
content of the degree-fiber formula for morphisms to `ℙ¹`. -/
structure RationalMap (C : SmoothProjectiveCurve) (m : ℕ) where
  coords : Fin m → C.FunctionField
  not_all_zero : ∃ i, coords i ≠ 0
