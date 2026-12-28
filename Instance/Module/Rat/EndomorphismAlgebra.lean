module
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.RingInvo
public import Def.v1.Atlas.EllipticCurves.code.TorsionEndomorphism.Part3
public import Theorem.Complex.Atlas.v1.EllipticCurves.code.TorsionEndomorphism
public import Abbrev.v1.Atlas.EllipticCurves.code.EndAlgebra
public import Instance.Ring.EndomorphismAlgebra
public import Instance.Algebra.Rat.EndomorphismAlgebra
@[expose] public section


namespace WeierstrassCurve.Affine

section

variable {F : Type u} [Field F] [DecidableEq F]
variable (E : WeierstrassCurve.Affine F)

/-- The endomorphism algebra is a `ℚ`-module via its `ℚ`-algebra structure. -/
noncomputable instance EndomorphismAlgebra.instModule :
    Module ℚ (EndomorphismAlgebra E) :=
  (EndomorphismAlgebra.instAlgebra E).toModule

end

end WeierstrassCurve.Affine
