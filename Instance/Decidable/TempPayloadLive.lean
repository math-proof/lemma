module
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part2
@[expose] public section


namespace CPythonListsort.AccessEvent

instance (event : AccessEvent) : Decidable event.TempPayloadLive := by
  unfold TempPayloadLive
  split <;> infer_instance

end CPythonListsort.AccessEvent
