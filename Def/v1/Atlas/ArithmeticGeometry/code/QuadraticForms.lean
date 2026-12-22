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
public import Instance.v1.Atlas.ArithmeticGeometry.code.QuadraticForms

@[expose] public section

open LinearMap (BilinMap BilinForm)


namespace QuadraticFormEquiv

section BilinQuadEquiv

variable {k : Type*} [Field k] [NeZero (2 : k)]

variable {V : Type*} [AddCommGroup V] [Module k V]
variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def matrixBilinEquiv :
    Matrix n n k ≃ₗ[k] BilinMap k (n → k) k :=
  Matrix.toLinearMap₂' k

noncomputable def bilinFormToMatrix :
    BilinMap k (n → k) k ≃ₗ[k] Matrix n n k :=
  LinearMap.toMatrix₂' k

noncomputable def matrixToQuadraticForm (A : Matrix n n k) : QuadraticForm k (n → k) :=
  A.toQuadraticMap'

noncomputable def quadraticFormToMatrix (Q : QuadraticForm k (n → k)) : Matrix n n k :=
  Q.toMatrix'

def Represents {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (Q : QuadraticForm R M) (a : R) : Prop :=
  ∃ v : M, v ≠ 0 ∧ Q v = a

noncomputable def quadraticFormRank (Q : QuadraticForm k (n → k)) : ℕ :=
  Q.toMatrix'.rank

def quadraticFormIsNondegenerate (Q : QuadraticForm k (n → k)) : Prop :=
  quadraticFormRank Q = Fintype.card n

end BilinQuadEquiv

noncomputable def sqMonoidHom (k : Type*) [Field k] : kˣ →* kˣ where
  toFun u := u ^ 2
  map_one' := one_pow 2
  map_mul' a b := mul_pow a b 2

noncomputable def squaresSubgroup (k : Type*) [Field k] : Subgroup kˣ := (sqMonoidHom k).range

def SquareClassGroup (k : Type*) [Field k] := kˣ ⧸ squaresSubgroup k
end QuadraticFormEquiv
