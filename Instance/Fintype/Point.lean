module
public import Def.v1.Atlas.EllipticCurves.code.PointCounting
@[expose] public section


section

variable {F : Type*} [Field F] [Fintype F] {W : WeierstrassCurve.Affine F}

/-- The point set $W(F)$ of a Weierstrass curve over a finite field is itself finite,
transported across `pointEquiv` from the (finite) type of optional nonsingular affine
pairs. -/
noncomputable instance pointFintypeInst : Fintype W.Point := by
  classical
  exact Fintype.ofEquiv _ pointEquiv.symm

end
