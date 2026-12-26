/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/QuadraticForms.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Def.v1.Atlas.ArithmeticGeometry.code.QuadraticForms
public import Instance.NormalSquaresSubgroup

@[expose] public section

open LinearMap (BilinMap BilinForm)


namespace QuadraticFormEquiv

noncomputable def toSquareClass (k : Type*) [Field k] : kˣ → SquareClassGroup k := QuotientGroup.mk

noncomputable def discrUnit (k : Type*) [Field k] [NeZero (2 : k)] {n : Type*} [Fintype n] [DecidableEq n]
    (Q : QuadraticMap k (n → k) k) (hQ : QuadraticForm.discr' Q ≠ 0) : kˣ :=
  Units.mk0 (QuadraticForm.discr' Q) hQ

noncomputable def discriminant (k : Type*) [Field k] [NeZero (2 : k)] {n : Type*} [Fintype n] [DecidableEq n]
    (Q : QuadraticMap k (n → k) k) (hQ : QuadraticForm.discr' Q ≠ 0) :
    SquareClassGroup k :=
  toSquareClass k (discrUnit k Q hQ)

end QuadraticFormEquiv
