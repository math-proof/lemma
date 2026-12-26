module
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.BlowupDefinition
@[expose] public section


namespace Blowup

section

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- The Rees algebra equipped with `reesGrading` is a graded ring. -/
noncomputable instance reesGradedRing : GradedRing (reesGrading I) :=
  { (reesGrading_isInternal I).chooseDecomposition with
    one_mem := reesGrading_one_mem I
    mul_mem := fun {_i} {_j} {_fi} {_fj} hi hj => reesGrading_mul_mem I hi hj }

end

end Blowup
