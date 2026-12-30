module
public import Structure.Analysis.Section_4_1
@[expose] public section

namespace Section_4_1

/-- Formal differences are equivalent when their cross sums agree. -/
instance PreInt.instSetoid : Setoid PreInt where
  r a b := a.minuend + b.subtrahend = b.minuend + a.subtrahend
  iseqv := {
    refl := fun _ => rfl
    symm := fun h => h.symm
    trans := by
      intro a b c hab hbc
      omega
  }

end Section_4_1
