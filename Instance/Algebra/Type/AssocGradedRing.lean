module
public import Instance.v1.Atlas.AlgebraicGeometryI.code.Lec20TangentCone
@[expose] public section


namespace Lec20TangentCone

section

variable {R : Type u} [CommRing R]

/-- The associated graded ring is an algebra over the residue field `R ⧸ 𝔪`. -/
noncomputable instance assocGradedRing.algebraQuot (𝔪 : Ideal R) :
    Algebra (R ⧸ 𝔪) (assocGradedRing 𝔪) := by
  unfold assocGradedRing
  apply Ideal.Quotient.algebraQuotientOfLEComap
  intro r hr
  show r ∈ (reesIdealFromBase 𝔪).comap (algebraMap R (reesAlgebra 𝔪))
  rw [Ideal.mem_comap]
  exact Ideal.mem_map_of_mem _ hr

end

end Lec20TangentCone
