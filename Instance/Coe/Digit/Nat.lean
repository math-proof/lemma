module
public import Abbrev.Analysis.Appendix_B_1
@[expose] public section


namespace AppendixB

instance Digit.instCoeNat : Coe Digit Nat where
  coe := toNat

end AppendixB
