module
public import Mathlib
public import Def.Analysis.Section_3_1
public import Abbrev.Set.Set.Function_Prop
@[expose] public section


namespace Chapter3

section

variable [SetTheory]

instance SetTheory.Set.instSDiff : SDiff Set where
  sdiff X Y := X.specify (fun x ↦ x.val ∉ Y)

end

end Chapter3
