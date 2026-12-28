/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/MergeAtSafety.lean -/

module
public import Structure.CPythonListsort.Code.Assembly.AccessTrace.Part7
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part5
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part6
public import Structure.CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess.MovementTraceSafe.EqFuelExhaustedTraceExecutionFalse.EqPushDepthsTraceExecution.allAccessesInBounds.tempPayloadAccessesLive
public import Def.CPythonListsort.Code.Assembly.SortSliceSafety
public import Def.CPythonListsort.Code.Transcription.MergeAt.Part3
public import Structure.CPythonListsort.MergeAtStableFrame.EqListlenS.EqBasekeysS.EqSizeSEntriesData.EqHasValuesSA.EqKeyCompareS.EqMrCurrentS.EqMrES.EqMrMaskS
@[expose] public section


namespace CPythonListsort.MergeAtStableFrame

universe u v
variable {κ : Type u} {ν : Type v}
/-- Safety facts at the boundary between `merge_at`'s trimming prefix and its
selected merge continuation. -/
structure MergeAtPreparationSafetyPost (pre : MergeState κ ν) (i : Nat)
    (execution : AccessTrace.TraceResult (MergeAtPreparation κ ν))
    (prepared : MergeAtPreparation κ ν) : Prop where
  resultEq : execution.result = some prepared
  traceSafe : TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess.MovementTraceSafe execution
  exactErasure : execution.erase = prepareMergeAt? pre i
  finishedSuccess : ∀ result, prepared = .finished result →
    result.returnCode = 0 ∧ result.fuelExhausted = false
  tempInvariant : TempStorageInv prepared.state.a prepared.state.alloced
  tempLive : prepared.state.a.Live
  valuesMode :
    SortSlice.ValuesModeInvariant prepared.state.a.hasValues prepared.state.data
  hasValuesFrame : prepared.state.a.hasValues = pre.a.hasValues
  storageFrame : prepared.state.a = pre.a
  allocedFrame : prepared.state.alloced = pre.alloced
  dataFrame : prepared.state.data = pre.data
  stableFrame : MergeAtStableFrame pre prepared.state

end CPythonListsort.MergeAtStableFrame
