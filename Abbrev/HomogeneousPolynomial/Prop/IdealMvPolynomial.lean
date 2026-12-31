module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
@[expose] public section


namespace HomogeneousPolynomial

/-- An ideal $I \subseteq R[X_1, \ldots, X_n]$ is homogeneous if every $f \in I$
has all of its homogeneous components in $I$. -/
abbrev IsHomogeneousIdeal {σ : Type*} {R : Type*} [CommSemiring R]
    (I : Ideal (MvPolynomial σ R)) : Prop :=
  letI := @MvPolynomial.gradedAlgebra σ R _
  I.IsHomogeneous (MvPolynomial.homogeneousSubmodule σ R)

end HomogeneousPolynomial
