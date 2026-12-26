module
public import Mathlib.AlgebraicGeometry.AffineScheme
@[expose] public section
open MvPolynomial AlgebraicGeometry CategoryTheory


namespace Lec1ZariskiNullstellensatz

/-- `Spec A` is an affine scheme. -/
instance spec_isAffine (A : CommRingCat) : IsAffine (Spec A) :=
  AlgebraicGeometry.isAffine_Spec A

end Lec1ZariskiNullstellensatz
