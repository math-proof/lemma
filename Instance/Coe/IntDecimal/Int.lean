module
public import Def.Analysis.Appendix_B_1.Part3
@[expose] public section


namespace AppendixB

instance IntDecimal.instCoeInt : Coe IntDecimal Int where
  coe := toInt

end AppendixB
