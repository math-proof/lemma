/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/MergeTracePrimitives.lean -/

module
public import Structure.CPythonListsort.Code.Assembly.AccessTrace.Part7
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part5
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part6
@[expose] public section


namespace CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess

universe u v
open SortSlice
open AccessTrace
/-- Complete local trace obligations shared by all merge movements. -/
structure MovementTraceSafe (execution : AccessTrace.TraceResult α) : Prop where
  fuel : execution.trace.fuelExhausted = false
  noPushes : execution.trace.pushDepths = []
  bounds : execution.trace.allAccessesInBounds
  tempLive : execution.trace.tempPayloadAccessesLive

end CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess
