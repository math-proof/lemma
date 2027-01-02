module
public import Theorem.AlgebraicGeometry.EllipticCurve.GaloisRepresentation.Part3
@[expose] public section


namespace MetaMathlibExt

open WeierstrassCurve in
/-- The invertible `ZMod p`-linear action of a Galois automorphism on `E[p]`. -/
noncomputable def galLinearEquiv (W : Affine ℚ) (p : ℕ)
    (σ : Field.absoluteGaloisGroup ℚ) :
    torsionPts W p ≃ₗ[ZMod p] torsionPts W p :=
  LinearEquiv.ofBijective _ (galLinearMap_bijective W p σ)

end MetaMathlibExt
