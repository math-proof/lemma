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
public import Def.v1.Atlas.EllipticCurves.code.Isogenies.Part6
@[expose] public section


namespace ProjectiveCurve

/-- The projective plane `ℙ²(L)` over a field `L`, modeled as the projectivization
of `Fin 3 → L`. -/
abbrev ProjectivePlane (L : Type*) [Field L] : Type _ :=
  Projectivization L (Fin 3 → L)

end ProjectiveCurve
open scoped Polynomial.Bivariate


namespace ProjectiveCurve

/-- The projective plane over the function field of a plane curve `f₁`. -/
noncomputable abbrev ProjectivePlaneOfFunctionField.{u} {k : Type u} [Field k] (f₁ : k[X][Y])
    [IsDomain (CoordinateRing f₁)] [Fact (Prime f₁)] : Type u :=
  ProjectivePlane (FunctionField f₁)

end ProjectiveCurve
