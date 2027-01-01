module
public import Instance.CoeSort.Set.Type
@[expose] public section


namespace Chapter3

abbrev SetTheory.Set.specify [SetTheory] (A:Set) (P: A → Prop) : Set := SetTheory.specify A P

end Chapter3
