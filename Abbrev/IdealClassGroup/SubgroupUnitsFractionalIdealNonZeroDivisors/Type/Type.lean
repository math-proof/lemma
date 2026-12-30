module
public import Mathlib.RingTheory.ClassGroup
@[expose] public section


namespace IdealClassGroup

/-- The subgroup of principal invertible fractional ideals (image of `K*` under
`toPrincipalIdeal`). -/
abbrev PrincipalFractionalIdeals (R : Type*) [CommRing R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K] := (toPrincipalIdeal R K).range

end IdealClassGroup
