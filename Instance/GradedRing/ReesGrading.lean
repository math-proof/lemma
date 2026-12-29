module

public import Mathlib.RingTheory.ReesAlgebra
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Theorem.v1.Atlas.AlgebraicGeometryI.code.BlowupAtPoint
@[expose] public section

open Polynomial AlgebraicGeometry

noncomputable section

namespace BlowupAtPoint

variable {R : Type*} [CommRing R] (I : Ideal R)

set_option synthInstance.maxHeartbeats 400000 in
/-- The Rees algebra together with `reesGrading` is a graded ring. -/
instance reesGradedRing : GradedRing (reesGrading I) :=
  { (reesGrading_isInternal I).chooseDecomposition with
    one_mem := reesGrading_one_mem I
    mul_mem := fun {_i} {_j} {_fi} {_fj} hi hj => reesGrading_mul_mem I hi hj }

end BlowupAtPoint
