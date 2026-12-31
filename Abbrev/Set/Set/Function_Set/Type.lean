module
public import Abbrev.Analysis.Section_3_1.Part3
@[expose] public section


namespace Chapter3

abbrev SetTheory.Set.iInter' [SetTheory] (I:Set) (β:I) (A: I → Set) : Set :=
  (A β).specify (P := fun x ↦ ∀ α:I, x.val ∈ A α)

end Chapter3
