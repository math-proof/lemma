module
public import Instance.Analysis.CStarAlgebra.Stinespring.Part2
@[expose] public section


namespace MetaMathlibExt.Stinespring

open scoped CStarAlgebra InnerProduct in
abbrev stinespringK (A H : Type u) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : A →CP (H →L[ℂ] H)) := UniformSpace.Completion (StinespringPre A H φ)

end MetaMathlibExt.Stinespring
