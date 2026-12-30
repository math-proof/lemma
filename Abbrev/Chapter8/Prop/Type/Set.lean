module
public import Mathlib
public import Theorem.Analysis.Section_8_4
public import Theorem.Analysis.Section_8_5.Part2
@[expose] public section


namespace Chapter8

/-- Definition 8.5.12 (Upper bounds and strict upper bounds) -/
abbrev IsUpperBound {X:Type} [PartialOrder X] (A:Set X) (x:X) : Prop :=
  ∀ y ∈ A, y ≤ x

end Chapter8


namespace Chapter8

abbrev IsStrictUpperBound {X:Type} [PartialOrder X] (A:Set X) (x:X) : Prop :=
  IsUpperBound A x ∧ x ∉ A

end Chapter8
