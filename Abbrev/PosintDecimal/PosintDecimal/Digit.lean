module
public import Def.Analysis.Appendix_B_1.Part2
@[expose] public section


namespace AppendixB

/-- An operation implicit in the proof of Theorem B.1.4: -/
abbrev PosintDecimal.append (p:PosintDecimal) (d:Digit) : PosintDecimal :=
  mk' p.head (p.digits.tail ++ [d]) p.head_ne_zero

end AppendixB
