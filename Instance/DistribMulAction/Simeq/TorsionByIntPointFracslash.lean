module
public import Instance.SMul.Simeq.TorsionByIntPointFracslash
@[expose] public section


namespace WeierstrassCurve.Affine.Point

noncomputable instance instDistribMulActionTorsionBy
    {R : Type*} {S : Type*} {K : Type*} [CommRing R] [CommRing S] [Field K]
    [DecidableEq K] {W' : Affine R} [Algebra R S] [Algebra R K] [Algebra S K]
    [IsScalarTower R S K] (n : ℕ) :
    DistribMulAction (K ≃ₐ[S] K) (Submodule.torsionBy ℤ (W'⁄K).Point n) where
  one_smul P := Subtype.ext <| one_smul _ (P : (W'⁄K).Point)
  mul_smul σ τ P := Subtype.ext <| mul_smul σ τ (P : (W'⁄K).Point)
  smul_zero σ := Subtype.ext <| smul_zero (A := (W'⁄K).Point) σ
  smul_add σ P Q := Subtype.ext <| smul_add σ (P : (W'⁄K).Point) (Q : (W'⁄K).Point)

end WeierstrassCurve.Affine.Point
