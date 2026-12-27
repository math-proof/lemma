module
public import Abbrev.v1.Atlas.AlgebraicGeometryI.code.LocallyFactorialDivisors
@[expose] public section


namespace LocallyFactorialDivisors

/-- The Picard group: Cartier divisors modulo principal Cartier divisors. -/
abbrev PicardGroup (R : Type*) [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :=
  CartierDivisorGroup R K ⧸ (toPrincipalIdeal R K).range

end LocallyFactorialDivisors
