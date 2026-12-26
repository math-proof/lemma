module
public import Abbrev.Analysis.Section_3_1.Part4
@[expose] public section


namespace Chapter3

section

variable [SetTheory]

instance SetTheory.Set.toNat : Coe Nat ℕ where
  coe n := nat_equiv.symm n

end

end Chapter3
