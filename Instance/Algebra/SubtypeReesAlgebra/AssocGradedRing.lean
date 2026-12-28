module
public import Instance.v1.Atlas.AlgebraicGeometryI.code.Lec20TangentCone
@[expose] public section


namespace Lec20TangentCone

section

variable {R : Type u} [CommRing R]

/-- The associated graded ring is an algebra over the Rees algebra via the quotient map. -/
noncomputable instance assocGradedRing.algebraRees (𝔪 : Ideal R) :
    Algebra (↥(reesAlgebra 𝔪)) (assocGradedRing 𝔪) := by
  unfold assocGradedRing; exact Ideal.Quotient.algebra _

end

end Lec20TangentCone
