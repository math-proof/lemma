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
public import Structure.IsogenyStandardForm.WithCurveData.IsogenyStandardForm.Type.Type.EqMulSPow.IsCoprime.Squarefree
@[expose] public section
open Polynomial
open scoped Polynomial.Bivariate


namespace IsogenyStandardForm.WithCurveData

universe u v
variable {F : Type u} [Field F]
section
variable (α : WithCurveData F)
/-- A triple of homogeneous polynomials of common degree `deg` in three variables,
used to represent a candidate rational map between projective plane curves. -/
structure HomogeneousTriple (k : Type u) [CommRing k] where
  ψ_x : MvPolynomial (Fin 3) k
  ψ_y : MvPolynomial (Fin 3) k
  ψ_z : MvPolynomial (Fin 3) k
  deg : ℕ
  hom_x : ψ_x.IsHomogeneous deg
  hom_y : ψ_y.IsHomogeneous deg
  hom_z : ψ_z.IsHomogeneous deg
end

end IsogenyStandardForm.WithCurveData
