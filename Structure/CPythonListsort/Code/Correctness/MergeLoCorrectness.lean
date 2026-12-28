/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/MergeLoCorrectness.lean -/

module

public import Def.CPythonListsort.Code.Correctness.EntrySnapshotPermutation
public import Def.CPythonListsort.Code.Assembly.MergeTracePrimitives.Part4
public import Structure.CPythonListsort.Code.Assembly.MergeLoSafety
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
public import Theorem.List.Atlas.CPythonListsort.Code.Assembly.GallopLeftSafety
public import Theorem.List.Atlas.CPythonListsort.Code.Assembly.GallopRightSafety
public import Def.CPythonListsort.Code.Assembly.MergeLoSafety.Part3
public import Structure.CPythonListsort.MergeLoStableFrame.MergeLoStorageFrame.MergeLoMachineInvariant.MergeLoSafetyPost.EqResultExecutionSomeResult.EqReturnCodeResult0.EqFuelExhaustedResultFalse.EqFuelExhaustedTraceExecutionFalse.allAccessesInBounds.tempPayloadAccessesLive.EqPushDepthsTraceExecution.EqMemoryEventsTraceExecution.EqEraseExecutionMergeLoOptionState_Ssa_Ssb_Na_NbCall.TempStorageInvA_AllocedStateResult.Live.EqSizeCellsA_ToNatAllocedStateResult.LeNaCallToNatAllocedStateResult.ValuesModeInvariantHasValuesA_DataStateResult.MergeLoStableFrameStateS.MergeAtSafetyGeometryPreScanned_Call.MergeGetmemRequestBoundFactsPreScanned_Na_Call.TempStorageInvA_AllocedStateCall.Live.ValuesModeInvariantHasValuesA_DataStateCall.MergeGetmemStoragePostState_OfNat64Na_MergeLoAllocatedCall.MergeLoStorageFrameStateS.ImpLeSPhysicalSlotsAState_DivPY_SSIZE_T_MAXPY_OBJECT_PTR_BYTES.MergeMemcpyCallsiteProvenanceContract.HasAccessTraceExecution.HasTempAccessTraceExecution.HasTempAccessTraceExecution.FunctionEqHasValuesAStateCallTrueHasAccessTraceExecution
public import Def.CPythonListsort.Code.Correctness.SortSliceRange
public import Structure.CPythonListsort.Code.Correctness.MergeLoInvariant
public import Def.CPythonListsort.Code.Correctness.MergeLoRegressionKernel
/-!
# Functional correctness of `merge_lo`

The central postcondition is exact equality of the affected whole-entry range
with the shared left-biased mathematical merge.  Sortedness, occurrence
stability, key/payload permutation, framing, and persistent snapshot
preservation are exposed as public consequences of that equality.
-/
public section




namespace CPythonListsort

open MergeLoStableFrame.MergeLoStorageFrame.MergeLoMachineInvariant

universe u v

variable {alpha : Type u} {nu : Type v}

/-- Public functional postcondition for the exact traced `merge_lo` execution
selected by `prepareMergeAt?`. -/
structure MergeLoCorrectnessPost
    (lt : BoolComparator alpha) (canonical : List (Occurrence alpha))
    (pre : MergeState (Occurrence alpha) nu) (scanned i : Nat)
    (call : MergeAtCall (Occurrence alpha) nu)
    (result : MergeLoResult (Occurrence alpha) nu) : Prop where
  safety : MergeLoSafetyPost pre scanned i call
    (mergeLoTraced? call.state call.ssa call.ssb call.na call.nb) result
  exactRange :
    (sortSliceRangeEntries result.state.data call.ssa.toNat
      (call.na + call.nb)).toList = mergeLoTargetEntries lt call
  sorted : Sorted (occurrenceComparator lt)
    (sortSliceRangeKeys result.state.data call.ssa.toNat
      (call.na + call.nb))
  stable : StableOccurrencePermutation lt canonical
    (sortSliceRangeKeys result.state.data call.ssa.toNat
      (call.na + call.nb)).toList
  rangeEntriesPerm :
    (sortSliceRangeEntries result.state.data call.ssa.toNat
      (call.na + call.nb)).toList.Perm
      (sortSliceRangeEntries call.state.data call.ssa.toNat
        (call.na + call.nb)).toList
  frame : EqualOutsideRange call.state.data result.state.data
    call.ssa.toNat (call.na + call.nb)

/-- Functional certificate for the untraced transcription. -/
structure MergeLoRawCorrectnessPost
    (lt : BoolComparator alpha)
    (call : MergeAtCall (Occurrence alpha) nu)
    (result : MergeLoResult (Occurrence alpha) nu) : Prop where
  resultEq : mergeLo? call.state call.ssa call.ssb call.na call.nb = some result
  exactRange :
    (sortSliceRangeEntries result.state.data call.ssa.toNat
      (call.na + call.nb)).toList = mergeLoTargetEntries lt call
  frame : EqualOutsideRange call.state.data result.state.data
    call.ssa.toNat (call.na + call.nb)

structure MergeLoLoopCorrectPost
    (lt : BoolComparator alpha)
    (call : MergeAtCall (Occurrence alpha) nu)
    (execution : Option (MergeLoResult (Occurrence alpha) nu))
    (result : MergeLoResult (Occurrence alpha) nu) : Prop where
  resultEq : execution = some result
  returnCode : result.returnCode = 0
  resultFuel : result.fuelExhausted = false
  semantic : MergeLoSemanticOutput lt call result.state

end CPythonListsort
