module
public import Abbrev.IdealClassGroup.Type.Type.Type
public import Abbrev.IdealClassGroup.SubgroupUnitsFractionalIdealNonZeroDivisors.Type.Type
@[expose] public section


namespace IdealClassGroup

section

variable (R : Type*) [CommRing R] [IsDomain R] (K : Type*) [Field K]
    [Algebra R K] [IsFractionRing R K]

/-- The quotient of invertible fractional ideals by principal ones inherits an abelian
group structure. -/
noncomputable instance instCommGroupQuotient :
    CommGroup (InvertibleFractionalIdeals R K ⧸ PrincipalFractionalIdeals R K) :=
  QuotientGroup.Quotient.commGroup _

end

end IdealClassGroup
