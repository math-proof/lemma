module
public import Abbrev.v1.Atlas.EllipticCurves.code.EndAlgebra
@[expose] public section


namespace WeierstrassCurve.Affine

section

variable {F : Type u} [Field F] [DecidableEq F]
variable (E : WeierstrassCurve.Affine F)

/-- The endomorphism algebra `End(E) ⊗_ℤ ℚ` is naturally a `ℚ`-algebra via the right tensor
factor. -/
noncomputable instance EndomorphismAlgebra.instAlgebra :
    Algebra ℚ (EndomorphismAlgebra E) :=
  Algebra.TensorProduct.rightAlgebra

end

end WeierstrassCurve.Affine
