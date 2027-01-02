module
public import Theorem.Analysis.CStarAlgebra.Stinespring.Part7
@[expose] public section
open scoped CStarAlgebra InnerProduct in


noncomputable def MetaMathlibExt.Stinespring.stinespringV.{u} (A H : Type u) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : A →CP (H →L[ℂ] H)) : H →L[ℂ] stinespringK A H φ :=
  UniformSpace.Completion.toComplL ∘L
    (stinespringV0 A H φ).mkContinuous (Real.sqrt ‖φ 1‖) (stinespringV0_bound A H φ)
