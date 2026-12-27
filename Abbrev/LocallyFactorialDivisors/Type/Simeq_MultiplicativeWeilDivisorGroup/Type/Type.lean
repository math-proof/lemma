module
public import Def.v1.Atlas.AlgebraicGeometryI.code.LocallyFactorialDivisors.Part6
@[expose] public section


namespace LocallyFactorialDivisors

/-- The Weil divisor class group, Weil divisors modulo principal Weil divisors. -/
abbrev WeilDivisorClassGroup (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (e : CartierDivisorGroup R K ≃* Multiplicative (WeilDivisorGroup R)) :=
  Multiplicative (WeilDivisorGroup R) ⧸ PrincipalWeilDivisors R K e

end LocallyFactorialDivisors
