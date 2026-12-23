module
public import Instance.SMul.Simeq.PointFracslash
@[expose] public section


namespace WeierstrassCurve.Affine.Point

noncomputable instance instDistribMulActionAlgEquiv
    {R : Type*} {S : Type*} {K : Type*} [CommRing R] [CommRing S] [Field K]
    [DecidableEq K] {W' : Affine R} [Algebra R S] [Algebra R K] [Algebra S K]
    [IsScalarTower R S K] :
    DistribMulAction (K ≃ₐ[S] K) (W'⁄K).Point where
  one_smul P := by cases P <;> rfl
  mul_smul σ τ P := by cases P <;> rfl
  smul_zero _ := rfl
  smul_add σ P Q := (Point.map σ.toAlgHom).map_add P Q

end WeierstrassCurve.Affine.Point
