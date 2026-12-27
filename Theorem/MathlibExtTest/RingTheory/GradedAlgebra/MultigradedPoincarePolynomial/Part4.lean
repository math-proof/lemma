module
public import Def.RingTheory.GradedAlgebra.MultigradedPoincarePolynomial
public import Theorem.Int.GradedAlgebra.MultigradedPoincarePolynomial
public import Abbrev.MultigradedPoincarePolynomial.Decomposition.Nat
open scoped DirectSum
open CategoryTheory CategoryTheory.Limits


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/RingTheory/GradedAlgebra/MultigradedPoincarePolynomial.lean -/
noncomputable section

namespace MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincarePolynomial

theorem diffPresAux : ∀ (i : ℕ) (β : Fin n →₀ Int)
    (x : ↥((MetaMathlibExt.baseChangedComplex resolution).X (i + 1))),
    x ∈ MetaMathlibExt.baseChangedDegreePiece targetGraded resolution ι resFree (i + 1) β →
    ModuleCat.Hom.hom ((MetaMathlibExt.baseChangedComplex resolution).d (i + 1) i) x ∈
      MetaMathlibExt.baseChangedDegreePiece targetGraded resolution ι resFree i β := by
  intro i β x _
  rw [pieceIsBot i β]
  have _hs := baseSubsingleton i
  change _ = 0
  exact Subsingleton.elim _ _

end MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincarePolynomial
end
