module
public import Mathlib
public import Abbrev.Analysis.Section_3_3_api
public import Abbrev.Analysis.Section_3_5.Part9
public import Abbrev.Set.Prop.Nat
@[expose] public section


namespace Chapter3

abbrev SetTheory.Set.finite [SetTheory] (X : SetTheory.Set) : Prop := ∃ n:ℕ, X.has_card n

abbrev SetTheory.Set.infinite [SetTheory] (X : SetTheory.Set) : Prop := ¬ finite X

end Chapter3
