module
public import Mathlib.AlgebraicGeometry.Modules.Tilde
@[expose] public section


namespace QCohMathlib

section

variable {R : CommRingCat.{u}}

open AlgebraicGeometry CategoryTheory TopologicalSpace in
/-- The tilde functor is the left adjoint of the `tilde ⊣ Γ` adjunction. -/
instance tilde_isLeftAdjoint : (tilde.functor R).IsLeftAdjoint :=
  tilde.adjunction.isLeftAdjoint

end

end QCohMathlib

open AlgebraicGeometry CategoryTheory TopologicalSpace in
/-- Instance: `tilde.functor R` is a left adjoint (to global sections on `Spec R`). -/
instance tilde_isLeftAdjoint_inst (R : CommRingCat.{u}) :
    (tilde.functor R).IsLeftAdjoint :=
  tilde.adjunction.isLeftAdjoint
