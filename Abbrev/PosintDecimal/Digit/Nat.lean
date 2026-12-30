module
public import Structure.Analysis.Appendix_B_1
@[expose] public section


namespace AppendixB

abbrev PosintDecimal.digit (p:PosintDecimal) (i:ℕ) : Digit :=
  if h: i < p.digits.length then p.digits[p.digits.length - i - 1] else 0

end AppendixB
