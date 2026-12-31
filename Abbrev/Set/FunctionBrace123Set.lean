module
public import Instance.OfNat.Object.Type
@[expose] public section


namespace Chapter3

open Classical in
noncomputable abbrev SetTheory.Set.index_example [SetTheory] : ({1,2,3}:Set) → Set :=
  fun i ↦ if i.val = 1 then {2,3} else if i.val = 2 then {3,4} else {4,5}

end Chapter3
