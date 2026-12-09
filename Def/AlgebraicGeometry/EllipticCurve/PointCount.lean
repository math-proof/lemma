/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/AlgebraicGeometry/EllipticCurve/PointCount.lean -/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Instance.AlgebraicGeometry.EllipticCurve.PointCount
public import Def.AlgebraicGeometry.EllipticCurve.PointCount.Part2
public import Def.AlgebraicGeometry.EllipticCurve.PointCount.Part3
public import Def.AlgebraicGeometry.EllipticCurve.PointCount.Part4

@[expose] public section

open Polynomial

/-!
# Point counts of elliptic curves over finite fields

This file defines the Frobenius trace of an elliptic curve over a finite field through its rational
point count. It also supplies a finiteness instance for the canonical affine point type.
-/


namespace WeierstrassCurve.Affine

universe u

variable {R : Type u} [CommRing R] (W : Affine R)

variable {F : Type u} [Field F]

variable (W : Affine F)

end WeierstrassCurve.Affine
