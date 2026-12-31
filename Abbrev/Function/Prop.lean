module
public import Instance.Analysis.Section_3_3
@[expose] public section


namespace Chapter3

abbrev Function.one_to_one [SetTheory] {X Y: Set} (f: Function X Y) : Prop := ∀ x x': X, x ≠ x' → f x ≠ f x'

/-- Definition 3.3.20 (Onto functions) -/
abbrev Function.onto [SetTheory] {X Y: Set} (f: Function X Y) : Prop := ∀ y: Y, ∃ x: X, f x = y

abbrev Function.bijective [SetTheory] {X Y: Set} (f: Function X Y) : Prop := f.one_to_one ∧ f.onto

end Chapter3
