module
public import Mathlib
@[expose] public section
open scoped LaurentPolynomial


namespace AlgebraicCombinatorics

section

variable (K : Type*) [CommSemiring K]

/-- Laurent polynomials form a commutative semiring.
This is part of Theorem `thm.fps.laure.laupol-ring`. -/
noncomputable instance laurentPolynomial_commSemiring : CommSemiring K[T;T⁻¹] := inferInstance

end

end AlgebraicCombinatorics
