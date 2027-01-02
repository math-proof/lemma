module
public import Mathlib
public import Abbrev.Analysis.Section_3_1
public import Instance.HasSubset.Set
public import Instance.HasSSubset.Set
public import Abbrev.Set.Type
@[expose] public section


namespace Chapter3

section

variable [SetTheory]

instance : CoeSort (Set) (Type v) where
  coe A := A.toSubtype

end

end Chapter3
