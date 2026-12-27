module
public import Def.RingTheory.GradedAlgebra.MultigradedPoincarePolynomial
public import Theorem.Int.GradedAlgebra.MultigradedPoincarePolynomial
public import Abbrev.MultigradedPoincarePolynomial.ProjectiveResolution
public import Abbrev.MultigradedPoincarePolynomial.FunctionNatType
open scoped DirectSum
open CategoryTheory CategoryTheory.Limits


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/RingTheory/GradedAlgebra/MultigradedPoincarePolynomial.lean -/
noncomputable section

namespace MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincarePolynomial

def trivialGrading {X : Type} [AddCommGroup X] [Module R X] [Module K X]
    [Subsingleton X] : MetaMathlibExt.MultigradedPolynomialModule K 0 X where
  component := fun _ => ⊥
  decomposition :=
    { decompose' := fun _ => 0
      left_inv := fun x => Subsingleton.elim _ _
      right_inv := fun x => Subsingleton.elim _ _ }
  smul_via_C := fun k m => Subsingleton.elim _ _
  monomial_mem := by
    intro a c α m _
    change _ = 0
    exact Subsingleton.elim _ _

def targetGraded : MetaMathlibExt.MultigradedPolynomialModule K n M :=
  trivialGrading

end MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincarePolynomial
end
