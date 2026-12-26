module
public import Abbrev.Analysis.Section_3_1.Part3
@[expose] public section


namespace Chapter3

section

variable [SetTheory]

instance SetTheory.Set.instIntersection : Inter Set where
  inter X Y := X.specify (fun x ↦ x.val ∈ Y)

end

end Chapter3
