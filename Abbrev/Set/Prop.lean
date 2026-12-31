module
public import Mathlib
public import Abbrev.Analysis.Section_3_3_api
public import Abbrev.Analysis.Section_3_1_api
public import Abbrev.Analysis.Section_3_2_api
public import Theorem.Analysis.Section_3_4.Part8
public import Theorem.Analysis.Section_3_5.Part11
public import Abbrev.Set.Set.Function
public import Abbrev.Set.Prop.Nat
@[expose] public section


namespace Chapter3

abbrev SetTheory.Set.finite [SetTheory] (X : SetTheory.Set) : Prop := ∃ n:ℕ, X.has_card n

abbrev SetTheory.Set.infinite [SetTheory] (X : SetTheory.Set) : Prop := ¬ finite X

end Chapter3
