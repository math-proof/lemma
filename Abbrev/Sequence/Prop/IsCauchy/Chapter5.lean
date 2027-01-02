module
public import Mathlib
public import Abbrev.Rat.Prop.Sequence
@[expose] public section


namespace Chapter5

abbrev Sequence.IsCauchy (a:Sequence) : Prop := ∀ ε > (0:ℚ), ε.EventuallySteady a

end Chapter5
