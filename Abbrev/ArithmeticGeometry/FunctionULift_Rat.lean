module
public import Mathlib.AlgebraicGeometry.Pullbacks
@[expose] public section


namespace ArithmeticGeometry

/-- The ring homomorphism $\mathrm{ULift}\, \mathbb{Q} \to \mathbb{Q}$ coming
from the canonical equivalence. A universe-polymorphism utility. -/
noncomputable abbrev uliftQToQ : ULift.{v, 0} ℚ →+* ℚ :=
  (ULift.ringEquiv (R := ℚ)).toRingHom

end ArithmeticGeometry
