module
public import Abbrev.Analysis.Section_8_1
@[expose] public section


namespace Chapter8

abbrev CountablyInfinite (X : Type) : Prop := EqualCard X ℕ

abbrev AtMostCountable (X : Type) : Prop := CountablyInfinite X ∨ Finite X

end Chapter8
