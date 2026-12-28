/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/Isogenies.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Squarefree.Basic
public import Def.v1.Atlas.EllipticCurves.code.Isogenies.Part9
public import Structure.IsogenyAlt.RationalMapPolynomialS.IsNonConstant.SendsBasePointToBasePoint
@[expose] public section
open Polynomial
open scoped Polynomial.Bivariate


namespace IsogenyStandardForm

universe u v
variable {F : Type u} [Field F]
/-- An isogeny in standard form together with curve data: the polynomial `f₁ = x³
+ ax + b` of the source curve, an auxiliary polynomial `w`, and the identity
`v³ · (s²f₁) = t² · w` (along with `IsCoprime v w` and `Squarefree f₁`). This
packages the algebraic conditions needed to prove the divisibility lemma
`v³ ∣ t²`. -/
structure WithCurveData (F : Type u) [Field F] extends IsogenyStandardForm F where
  f₁ : F[X]
  w : F[X]
  identity : v ^ 3 * (s ^ 2 * f₁) = t ^ 2 * w
  coprime_vw : IsCoprime v w
  squarefree_f₁ : Squarefree f₁

end IsogenyStandardForm
