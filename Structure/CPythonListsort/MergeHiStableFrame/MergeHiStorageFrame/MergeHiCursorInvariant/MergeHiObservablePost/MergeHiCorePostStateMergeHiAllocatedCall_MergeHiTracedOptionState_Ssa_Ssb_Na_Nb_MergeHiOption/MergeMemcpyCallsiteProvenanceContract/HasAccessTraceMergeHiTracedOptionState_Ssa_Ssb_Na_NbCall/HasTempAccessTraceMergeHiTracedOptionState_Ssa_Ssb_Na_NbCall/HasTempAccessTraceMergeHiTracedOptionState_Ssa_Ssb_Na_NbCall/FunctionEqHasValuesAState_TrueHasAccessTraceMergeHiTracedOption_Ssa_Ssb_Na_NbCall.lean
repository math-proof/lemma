/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/MergeHiSafety.lean -/

module
public import Def.CPythonListsort.Code.Assembly.MergeTracePrimitives.Part6
public import Def.CPythonListsort.Code.Assembly.MergeTracePrimitives.Part2
public import Structure.CPythonListsort.Code.Transcription.MergeState.Part3
public import Structure.CPythonListsort.TempRangeInBounds.MergeMovementFrame.EqMinGallopS.EqListlenS.EqBasekeysS.EqSizeSEntriesData.EqSizeSCellsA.EqBackingSA.EqHasValuesSA.EqAllocedS.EqPendingS.EqKeyCompareS.EqMrCurrentS.EqMrES.EqMrMaskS
public import Structure.CPythonListsort.Code.Assembly.AccessTrace.Part7
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part5
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part6
public import Structure.CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess.MovementTraceSafe.EqFuelExhaustedTraceExecutionFalse.EqPushDepthsTraceExecution.allAccessesInBounds.tempPayloadAccessesLive
public import Def.CPythonListsort.Code.Transcription.MergeHi.Part4
public import Def.CPythonListsort.Code.Transcription.TempStorageInvariant
public import Def.CPythonListsort.Code.Assembly.SortSliceSafety
public import Def.CPythonListsort.Code.Transcription.SortSlice.Part5
public import Structure.CPythonListsort.Code.Transcription.MergeHi
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part8
public import Structure.CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess.MainDataCopyDecrPost.EqResultMainDataCopyDecrTracedOptionStateDstSrcSomeResult.MovementTraceSafeMainDataCopyDecrTracedOptionStateDstSrc.EqEraseMainDataCopyDecrTracedOption_Dst_MergeHiCopyDataDecrOptionState_Src.MergeMovementFrameStateS.TempStorageInvA_AllocedStateResult.Live.ValuesModeInvariantHasValuesA_DataStateResult.EqDstResultSubDst1.EqSrcResultSubSrc1
public import Structure.CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess.MainDataMemmovePost.EqResultMainDataMemmoveTracedOptionStateDstSrcCountSomeResult.MovementTraceSafeMainDataMemmoveTracedOptionStateDstSrcCount.EqEraseMainDataMemmoveTracedOptionState_Src_MainDataMemmoveOption_Dst_Count.MergeMovementFrameStateResult.TempStorageInvA_AllocedResult.Live.ValuesModeInvariantHasValuesA_DataResult.EqAccessesTraceMainDataMemmoveTracedOptionStateDstSrcCount
public import Structure.CPythonListsort.Code.Assembly.MergeGetmemRequestBound
public import Def.CPythonListsort.Code.Assembly.MergeGetmemStorageValid.Part2
public import Structure.CPythonListsort.Code.Assembly.MergeHiSafety
public import Structure.CPythonListsort.MergeHiStableFrame.MergeHiStorageFrame.MergeHiCursorInvariant.MergeHiCorePost.EqResultExecutionSomeResult.EqReturnCodeResult0.EqFuelExhaustedResultFalse.MovementTraceSafeExecution.EqEraseExecutionReference.TempStorageInvA_AllocedStateResult.Live.LeRequestToNatAllocedStateResult.ValuesModeInvariantHasValuesA_DataStateResult.MergeHiStableFrameOriginStateResult.MergeHiStorageFrameOriginStateResult
public import Structure.CPythonListsort.Code.Assembly.MergeMemcpyProvenance
public import Def.CPythonListsort.Code.Transcription.MergeHi.Part5
public import Def.CPythonListsort.Code.Transcription.Gallop.Part2
public import Structure.CPythonListsort.MergeHiResult.MergeState.Int.Bool
public import Def.CPythonListsort.Code.Assembly.MergeHiSafety.Part4
public import Def.CPythonListsort.Code.Assembly.MergeHiSafety
public import Def.CPythonListsort.Code.Assembly.MergeTracePrimitives.Part4
@[expose] public section


namespace CPythonListsort.MergeHiStableFrame.MergeHiStorageFrame.MergeHiCursorInvariant

universe u v
variable {κ : Type u} {ν : Type v}
/-- Observable evidence separated from the recursive lockstep proof.  These
witnesses rule out a vacuous safety result: the successful merge really reads
the input, writes and later reads temporary storage, and preserves the
classified-`memcpy` provenance boundary. -/
structure MergeHiObservablePost
    (call : MergeAtCall κ ν) (result : MergeHiResult κ ν) : Prop where
  core : MergeHiCorePost (mergeHiAllocated call).state call.nb
    (mergeHiTraced? call.state call.ssa call.ssb call.na call.nb)
    (mergeHi? call.state call.ssa call.ssb call.na call.nb) result
  memcpyProvenance : MergeMemcpyCallsiteProvenanceContract κ ν
  inputKeyEvent :
    (mergeHiTraced? call.state call.ssa call.ssb call.na
      call.nb).trace.HasAccess .read .inputKeys
  tempWriteEvent :
    (mergeHiTraced? call.state call.ssa call.ssb call.na
      call.nb).trace.HasTempAccess .write
  tempReadEvent :
    (mergeHiTraced? call.state call.ssa call.ssb call.na
      call.nb).trace.HasTempAccess .read
  synchronizedValuesEvent : call.state.a.hasValues = true →
    (mergeHiTraced? call.state call.ssa call.ssb call.na
      call.nb).trace.HasAccess .read .synchronizedValues

end CPythonListsort.MergeHiStableFrame.MergeHiStorageFrame.MergeHiCursorInvariant
