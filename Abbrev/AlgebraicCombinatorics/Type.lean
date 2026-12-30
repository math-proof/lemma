module
public import Mathlib
@[expose] public section


namespace AlgebraicCombinatorics

/-- A "level" is a half-integer, represented as p + 1/2 for some integer p.
We represent it simply by the integer p. -/
abbrev Level := ℤ

/-- The ring (ℤ[z^±])[[q]] for Jacobi's triple product identity.
This is the ring of formal power series in q with coefficients that are
Laurent polynomials in z over ℤ. -/
abbrev JacobiRing := PowerSeries (LaurentPolynomial ℤ)

/--
A weak composition is a finite tuple of nonnegative integers.

(Definition def.fps.wcomps, part (a))
-/
abbrev WeakComposition := List ℕ

end AlgebraicCombinatorics
