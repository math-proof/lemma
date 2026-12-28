module
public import Abbrev.Analysis.CStarAlgebra.Stinespring
@[expose] public section


namespace MetaMathlibExt.Stinespring

open scoped CStarAlgebra InnerProduct in
noncomputable instance StinespringPre_seminormed (A H : Type u) [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (φ : A →CP (H →L[ℂ] H)) :
    SeminormedAddCommGroup (StinespringPre A H φ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := stinespringCore A H φ)

end MetaMathlibExt.Stinespring
