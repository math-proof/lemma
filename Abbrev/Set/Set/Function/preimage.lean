module
public import Mathlib
public import Def.Analysis.Section_3_1
public import Abbrev.Set.Set.Function_Prop
@[expose] public section


namespace Chapter3

/--
  Definition 3.4.4 (inverse images).
  Again, it is not required that {lean}`U` be a subset of {lean}`Y`.
-/
abbrev SetTheory.Set.preimage [SetTheory] {X Y:Set} (f:X → Y) (U: Set) : Set := X.specify (P := fun x ↦ (f x).val ∈ U)

end Chapter3
