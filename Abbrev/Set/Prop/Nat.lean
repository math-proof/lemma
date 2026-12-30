module
public import Instance.Analysis.Section_3_6
@[expose] public section


namespace Chapter3

/-- Definition 3.6.5 -/
abbrev SetTheory.Set.has_card [SetTheory] (X : SetTheory.Set) (n:ℕ) : Prop := X ≈ Fin n

end Chapter3
