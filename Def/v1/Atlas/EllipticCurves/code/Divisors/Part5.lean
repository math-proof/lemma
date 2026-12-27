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
public import Structure.RationalMap.FunctionFin_FunctionField.Any_NeCoords_0

@[expose] public section

noncomputable section

open Finsupp

variable {P : Type*}

noncomputable section

attribute [instance] SmoothProjectiveCurve.fieldInst

/-- A rational map is *defined at* a point `P` if there exists a rescaling
`c ∈ k(C)^×` so that every coordinate `c · coords i` has nonnegative valuation
at `P` and at least one has valuation zero. -/
def RationalMap.isDefinedAt {C : SmoothProjectiveCurve} {m : ℕ}
    (φ : RationalMap C m) (P : C.Point) : Prop :=
  ∃ (c : C.FunctionField), c ≠ 0 ∧
    (∀ i, (0 : WithTop ℤ) ≤ C.val P (c * φ.coords i)) ∧
    (∃ i, C.val P (c * φ.coords i) = 0)

/-- A rational map is a *morphism* if it is defined at every point. -/
def RationalMap.isMorphism {C : SmoothProjectiveCurve} {m : ℕ}
    (φ : RationalMap C m) : Prop :=
  ∀ P : C.Point, φ.isDefinedAt P

end
end
