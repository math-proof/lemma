module
public import Abbrev.v1.Atlas.EllipticCurves.code.EndAlgebra
@[expose] public section


namespace WeierstrassCurve.Affine

section

variable {F : Type u} [Field F] [DecidableEq F]
variable (E : WeierstrassCurve.Affine F)

/-- The endomorphism algebra `End(E) ⊗_ℤ ℚ` inherits a ring structure from the tensor
product of rings. -/
noncomputable instance EndomorphismAlgebra.instRing : Ring (EndomorphismAlgebra E) :=
  inferInstance

end

end WeierstrassCurve.Affine
