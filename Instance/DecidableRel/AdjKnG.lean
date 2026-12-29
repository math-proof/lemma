module
public import Def.Combinatorics.SimpleGraph.KneserLovasz.Part4
@[expose] public section


namespace MathlibExt.Combinatorics.SimpleGraph.KneserLovaszWanted

noncomputable instance knGDec {n : ℕ}
    (L : Finset (Bool × Fin n) → Bool × Fin n) :
    DecidableRel (knG L).Adj :=
  Classical.decRel _

end MathlibExt.Combinatorics.SimpleGraph.KneserLovaszWanted
