module
public import Theorem.RingTheory.GradedAlgebra.MultigradedPoincareFiniteSupport
public import Lemma.Int.GradedAlgebra.MultigradedPoincareFiniteSupport
public import Abbrev.MultigradedPoincareFiniteSupport.Decomposition.Nat
open scoped DirectSum
open CategoryTheory CategoryTheory.Limits


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/RingTheory/GradedAlgebra/MultigradedPoincareFiniteSupport.lean -/
noncomputable section

namespace MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincareFiniteSupport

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

end MathlibExtTest.RingTheory.GradedAlgebra.MultigradedPoincareFiniteSupport
end
