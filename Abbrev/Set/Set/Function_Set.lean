module
public import Abbrev.Set.Object.All
@[expose] public section


namespace Chapter3

/-- Definition 3.5.6 (indexed product) -/
abbrev SetTheory.Set.iProd [SetTheory] {I: Set} (X: I → Set) : Set :=
  ((iUnion I X)^I).specify (fun t ↦ ∃ x : ∀ i, X i, t = tuple x)

end Chapter3
