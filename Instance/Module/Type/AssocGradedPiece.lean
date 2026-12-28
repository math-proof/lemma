module
public import Instance.AddCommGroup.AssocGradedPiece
@[expose] public section


namespace Lec20TangentCone

section

variable {R : Type u} [CommRing R]

/-- The `R`-module structure on the graded piece `𝔪^n / 𝔪^{n+1}`. -/
instance assocGradedPiece.module (𝔪 : Ideal R) (n : ℕ) :
    Module R (assocGradedPiece 𝔪 n) := by
  unfold assocGradedPiece
  infer_instance

end

end Lec20TangentCone
