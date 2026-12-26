module
public import Abbrev.Analysis.Section_3_1.Part4
@[expose] public section


namespace Chapter3

section

variable [SetTheory]

instance SetTheory.Set.instNatCast : NatCast Nat where
  natCast n := nat_equiv n

end

end Chapter3
