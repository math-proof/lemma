module
public import Instance.CPythonListsort.Code.Assembly.AccessTrace
@[expose] public section


namespace CPythonListsort.AccessTrace

instance (trace : AccessTrace) : Decidable trace.allAccessesInBounds :=
  inferInstanceAs (Decidable (∀ event ∈ trace.accesses, event.InBounds))

end CPythonListsort.AccessTrace
