module
public import Instance.HasSubset.Set
@[expose] public section


namespace Chapter3

section

variable [SetTheory]

instance SetTheory.Set.instSSubset : HasSSubset Set where
  SSubset X Y := X ⊆ Y ∧ X ≠ Y

end

end Chapter3
