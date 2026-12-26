module
public import Def.Analysis.Appendix_B_1.Part2
@[expose] public section


namespace AppendixB

instance PosintDecimal.instCoeNat : Coe PosintDecimal Nat where
  coe := toNat

end AppendixB
