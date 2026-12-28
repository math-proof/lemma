module
public import Def.v1.Atlas.EllipticCurves.code.Theorem136.Part2
@[expose] public section


namespace EllipticCurve

section

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]

/-- Since $\deg(X^2 - \Delta_\pi) \neq 0$, the endomorphism algebra is nontrivial. -/
noncomputable instance EndAlgebra.instNontrivial
    (W : WeierstrassCurve.Affine F) : Nontrivial (EndAlgebra W) :=
  AdjoinRoot.nontrivial (f := endPoly W) (endPoly_degree_ne_zero W)

end

end EllipticCurve
