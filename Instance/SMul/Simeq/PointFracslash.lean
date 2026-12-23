module
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
@[expose] public section


namespace WeierstrassCurve.Affine.Point

noncomputable instance instSMulAlgEquiv
    {R : Type*} {S : Type*} {K : Type*} [CommRing R] [CommRing S] [Field K]
    [DecidableEq K] {W' : Affine R} [Algebra R S] [Algebra R K] [Algebra S K]
    [IsScalarTower R S K] : SMul (K ≃ₐ[S] K) (W'⁄K).Point :=
  ⟨fun σ P => Point.map σ.toAlgHom P⟩

end WeierstrassCurve.Affine.Point
