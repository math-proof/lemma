module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics

section

variable (K : Type*) [CommSemiring K]

/-- Laurent polynomials form a K-algebra.
This is part of Theorem `thm.fps.laure.laupol-ring`. -/
noncomputable instance laurentPolynomial_algebra : Algebra K (LaurentPolynomial K) := inferInstance

end

end AlgebraicCombinatorics
