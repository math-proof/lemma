module
public import Mathlib
@[expose] public section
open scoped LaurentPolynomial


namespace AlgebraicCombinatorics

section

variable (K : Type*) [CommRing K]

/-- When K is a CommRing, Laurent polynomials form a CommRing.
This is part of Theorem `thm.fps.laure.laupol-ring`. -/
noncomputable instance laurentPolynomial_commRing : CommRing K[T;T⁻¹] := inferInstance

end

end AlgebraicCombinatorics
