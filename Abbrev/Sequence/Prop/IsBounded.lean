module
public import Mathlib
public import Abbrev.Sequence.Prop.Rat
@[expose] public section


namespace Chapter5

abbrev Sequence.IsBounded (a:Sequence) : Prop := ∃ M ≥ 0, a.BoundedBy M

end Chapter5
