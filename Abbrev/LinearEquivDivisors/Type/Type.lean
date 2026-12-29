module
public import Abbrev.v1.Atlas.AlgebraicGeometryI.code.LinearEquivDivisors
@[expose] public section


namespace LinearEquivDivisors

/-- The subgroup of principal Weil divisors inside the full Weil divisor group. -/
abbrev PrincipalDivisors (Y : Type*) := AddSubgroup (WeilDivisorGroup Y)

end LinearEquivDivisors
