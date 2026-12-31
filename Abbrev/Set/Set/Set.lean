module
public import Abbrev.Analysis.Section_3_5
@[expose] public section


namespace Chapter3

/-- Definition 3.5.4 (Cartesian product) -/
abbrev SetTheory.Set.cartesian [SetTheory] (X Y:Set) : Set :=
  union (X.replace (P := fun x z ↦ z = slice x Y) (by intro _ _ _ ⟨h1, h2⟩; exact h1.trans h2.symm))

end Chapter3
