module
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.ConicRational
@[expose] public section


namespace ConicRational

section

variable (k : Type*) [Field k]

/-- Over a field, the hyperbola coordinate ring `k[X, X⁻¹]` is an integral domain. -/
noncomputable instance hyperbolaIsDomain :
    IsDomain (AdjoinRoot (hyperbolaPoly k)) := by
  haveI : IsLocalization.Away (Polynomial.X : Polynomial k) (AdjoinRoot (hyperbolaPoly k)) :=
    adjoinRoot_isLocalization (Polynomial k) Polynomial.X
  exact IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_X_le_nonZeroDivisors k)

end

end ConicRational
