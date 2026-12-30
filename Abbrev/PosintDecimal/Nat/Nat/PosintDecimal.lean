module
public import Mathlib
public import Theorem.Analysis.Appendix_B_1.Part7
public import Abbrev.PosintDecimal.FunctionNatS.PosintDecimal
@[expose] public section


namespace AppendixB

abbrev PosintDecimal.sum_digit (p q:PosintDecimal) (i:ℕ) : ℕ :=
  if (p.digit i + q.digit i + (p.carry q) i < 10) then
    p.digit i + q.digit i + (p.carry q) i
  else
    p.digit i + q.digit i + (p.carry q) i - 10

end AppendixB
