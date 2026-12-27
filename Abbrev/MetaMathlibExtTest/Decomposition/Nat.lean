module
public import Theorem.MathlibExtTest.RingTheory.GradedAlgebra.MultigradedBetti.Part3
@[expose] public section


namespace MetaMathlibExtTest

noncomputable abbrev decompAux (i : ℕ) : DirectSum.Decomposition
    (fun β => MetaMathlibExt.baseChangedDegreePiece targetGraded resolution ι resFree i β) := by
  have _hs := baseSubsingleton i
  refine { decompose' := fun _ => 0, left_inv := ?_, right_inv := ?_ } <;>
    intro x <;> exact Subsingleton.elim _ _

end MetaMathlibExtTest
