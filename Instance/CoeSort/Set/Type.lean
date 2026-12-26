module
public import Abbrev.Analysis.Section_3_1.Part2
@[expose] public section


namespace Chapter3

section

variable [SetTheory]

instance : CoeSort (Set) (Type v) where
  coe A := A.toSubtype

end

end Chapter3
