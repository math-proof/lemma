module
public import Structure.Analysis.Appendix_B_1
@[expose] public section


namespace AppendixB

abbrev PosintDecimal.head (p:PosintDecimal): Digit := p.digits.head p.nonempty

end AppendixB
