module
public import Lemma.Submodule.SMul.in.TorsionByIntPointFracslash.In_TorsionByIntPointFracslash
@[expose] public section


namespace WeierstrassCurve.Affine.Point

noncomputable instance instSMulTorsionBy
    {R : Type*} {S : Type*} {K : Type*} [CommRing R] [CommRing S] [Field K]
    [DecidableEq K] {W' : Affine R} [Algebra R S] [Algebra R K] [Algebra S K]
    [IsScalarTower R S K] (n : ℕ) :
    SMul (K ≃ₐ[S] K) (Submodule.torsionBy ℤ (W'⁄K).Point n) :=
  ⟨fun σ P => ⟨σ • (P : (W'⁄K).Point),
    Submodule.SMul.in.TorsionByIntPointFracslash.In_TorsionByIntPointFracslash σ P.property⟩⟩

end WeierstrassCurve.Affine.Point
