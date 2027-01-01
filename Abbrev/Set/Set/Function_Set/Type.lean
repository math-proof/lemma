module
public import Mathlib
public import Def.Analysis.Section_3_1
public import Abbrev.Set.Set.Function_Prop
@[expose] public section


namespace Chapter3

abbrev SetTheory.Set.iInter' [SetTheory] (I:Set) (β:I) (A: I → Set) : Set :=
  (A β).specify (P := fun x ↦ ∀ α:I, x.val ∈ A α)

end Chapter3
