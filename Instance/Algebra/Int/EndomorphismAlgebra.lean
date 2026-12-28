module
public import Abbrev.v1.Atlas.EllipticCurves.code.EndAlgebra
@[expose] public section


namespace WeierstrassCurve.Affine

section

variable {F : Type u} [Field F] [DecidableEq F]
variable (E : WeierstrassCurve.Affine F)

/-- The endomorphism algebra also inherits a `ℤ`-algebra structure. -/
noncomputable instance EndomorphismAlgebra.instAlgebraInt :
    Algebra ℤ (EndomorphismAlgebra E) :=
  inferInstance

end

end WeierstrassCurve.Affine
