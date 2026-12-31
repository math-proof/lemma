module
public import Def.Analysis.Appendix_B_1
@[expose] public section


namespace AppendixB

abbrev Digit.mk {n:ℕ} (h: n < 10) : Digit := ⟨n, h⟩

end AppendixB
