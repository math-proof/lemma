module
public import Abbrev.Analysis.Section_3_1.Part4
@[expose] public section


namespace Chapter3

/-- Indexed union -/
abbrev SetTheory.Set.iUnion [SetTheory] (I: Set) (A: I → Set) : Set :=
  union (I.replace (P := fun α S ↦ S = A α) (by intro _ _ _ ⟨h1, h2⟩; exact h1.trans h2.symm))

end Chapter3
