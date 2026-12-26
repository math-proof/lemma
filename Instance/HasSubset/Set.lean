module
public import Instance.Analysis.Section_3_1
@[expose] public section


namespace Chapter3

section

variable [SetTheory]

/-- Definition 3.1.14 (Subset). -/
instance SetTheory.Set.instSubset : HasSubset Set where
  Subset X Y := ∀ x, x ∈ X → x ∈ Y

end

end Chapter3
