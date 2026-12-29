module
public import Instance.SeminormedAddCommGroup.StinespringPre
@[expose] public section


namespace MetaMathlibExt.Stinespring

open scoped CStarAlgebra InnerProduct in
noncomputable instance StinespringPre_inner (A H : Type u) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : A →CP (H →L[ℂ] H)) : InnerProductSpace ℂ (StinespringPre A H φ) :=
  InnerProductSpace.ofCore (stinespringCore A H φ)

end MetaMathlibExt.Stinespring
