module
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part6
@[expose] public section


namespace CPythonListsort.AccessTrace

instance (trace : AccessTrace) : Decidable trace.tempPayloadAccessesLive :=
  inferInstanceAs (Decidable (∀ event ∈ trace.accesses, event.TempPayloadLive))

end CPythonListsort.AccessTrace
