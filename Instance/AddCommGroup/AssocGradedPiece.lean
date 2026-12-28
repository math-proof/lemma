module
public import Def.v1.Atlas.AlgebraicGeometryI.code.Lec20TangentCone.Part7
@[expose] public section


namespace Lec20TangentCone

section

variable {R : Type u} [CommRing R]

/-- The additive group structure on the graded piece `𝔪^n / 𝔪^{n+1}`. -/
instance assocGradedPiece.addCommGroup (𝔪 : Ideal R) (n : ℕ) :
    AddCommGroup (assocGradedPiece 𝔪 n) := by
  unfold assocGradedPiece
  infer_instance

end

end Lec20TangentCone
