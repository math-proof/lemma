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
@[expose] public section
open Finsupp


variable {P : Type*}
/-- A smooth projective curve, represented abstractly by a type of points
`Point`, a function field `FunctionField` (a field), and a discrete-valuation
map `val P : FunctionField → WithTop ℤ` at each point `P` satisfying the
standard axioms of a normalized valuation: `val P 0 = ⊤`, `val P 1 = 0`,
`val P (fg) = val P f + val P g`, `val P (f+g) ≥ min (val P f) (val P g)`,
finiteness at nonzero elements, and surjectivity onto `ℤ`. -/
structure SmoothProjectiveCurve where
  Point : Type*
  FunctionField : Type*
  [fieldInst : Field FunctionField]
  val : Point → FunctionField → WithTop ℤ
  val_zero : ∀ P, val P 0 = ⊤
  val_one : ∀ P, val P 1 = 0
  val_mul : ∀ P f g, val P (f * g) = val P f + val P g
  val_add : ∀ P f g, min (val P f) (val P g) ≤ val P (f + g)
  val_ne_top : ∀ P (f : FunctionField), f ≠ 0 → val P f ≠ ⊤
  val_surj : ∀ P (n : ℤ), ∃ f : FunctionField, f ≠ 0 ∧ val P f = ↑n

attribute [instance] SmoothProjectiveCurve.fieldInst
