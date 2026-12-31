module
public import Abbrev.Set.Type.Ne
public import Abbrev.Set.Set.Function_Set.Type
@[expose] public section


namespace Chapter3

noncomputable abbrev SetTheory.Set.iInter [SetTheory] (I: Set) (hI: I ≠ ∅) (A: I → Set) : Set :=
  iInter' I (nonempty_choose hI) A

end Chapter3
