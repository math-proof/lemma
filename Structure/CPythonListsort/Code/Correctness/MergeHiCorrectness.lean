/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/MergeHiCorrectness.lean -/

module

public import Def.CPythonListsort.Code.Correctness.EntrySnapshotPermutation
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
public import Structure.CPythonListsort.Code.Assembly.MergeMemcpyProvenance
public import Def.CPythonListsort.Code.Transcription.MergeHi.Part5
public import Def.CPythonListsort.Code.Transcription.Gallop.Part2
public import Structure.CPythonListsort.MergeHiResult.MergeState.Int.Bool
public import Def.CPythonListsort.Code.Assembly.MergeHiSafety.Part4
public import Def.CPythonListsort.Code.Assembly.MergeTracePrimitives.Part4
public import Structure.CPythonListsort.MergeHiStableFrame.MergeHiStorageFrame.MergeHiCursorInvariant.MergeHiSafetyPost.EqResultExecutionSomeResult.EqReturnCodeResult0.EqFuelExhaustedResultFalse.EqFuelExhaustedTraceExecutionFalse.allAccessesInBounds.tempPayloadAccessesLive.EqPushDepthsTraceExecution.EqMemoryEventsTraceExecution.EqEraseExecutionMergeHiOptionState_Ssa_Ssb_Na_NbCall.TempStorageInvA_AllocedStateResult.Live.EqSizeCellsA_ToNatAllocedStateResult.LeNbCallToNatAllocedStateResult.ValuesModeInvariantHasValuesA_DataStateResult.MergeHiStableFrameStateS.MergeAtSafetyGeometryPreScanned_Call.MergeGetmemRequestBoundFactsPreScanned_Nb_Call.TempStorageInvA_AllocedStateCall.Live.ValuesModeInvariantHasValuesA_DataStateCall.LtNb_NaCall.MergeGetmemStoragePostState_OfNat64Nb_MergeHiAllocatedCall.MergeHiStorageFrameStateS.ImpLeSPhysicalSlotsAState_DivPY_SSIZE_T_MAXPY_OBJECT_PTR_BYTES.MergeMemcpyCallsiteProvenanceContract.HasAccessTraceExecution.HasTempAccessTraceExecution.HasTempAccessTraceExecution.FunctionEqHasValuesAStateCallTrueHasAccessTraceExecution
public import Def.CPythonListsort.Code.Correctness.SortSliceRange
public import Theorem.CPythonListsort.Code.Correctness.MergeHiInvariant
/-!
# Public functional postcondition for `merge_hi`

The physical algorithm fills its output from right to left, but its observable
specification is the ordinary forward, left-biased `stableEntryMerge` of the
two post-trimming input runs.  Keeping the exact whole-entry equality in the
public postcondition makes sortedness, occurrence stability, payload
permutation, framing, and persistent input snapshots consequences of one
semantic result rather than independent key-only claims.
-/
public section




namespace CPythonListsort

open MergeHiStableFrame.MergeHiStorageFrame.MergeHiCursorInvariant

universe u v

variable {alpha : Type u} {nu : Type v}

/-- Functional correctness certificate for the exact traced `merge_hi`
execution selected by `prepareMergeAt?`.

`exactRange` is the central result: the affected whole-entry range is exactly
the shared left-biased mathematical merge.  The remaining fields expose the
standard public sortedness, stability, whole-entry permutation, and frame
interfaces without asking downstream clients to unfold that target. -/
structure MergeHiCorrectnessPost
    (lt : BoolComparator alpha) (canonical : List (Occurrence alpha))
    (pre : MergeState (Occurrence alpha) nu) (scanned i : Nat)
    (call : MergeAtCall (Occurrence alpha) nu)
    (result : MergeHiResult (Occurrence alpha) nu) : Prop where
  safety : MergeHiSafetyPost pre scanned i call
    (mergeHiTraced? call.state call.ssa call.ssb call.na call.nb) result
  exactRange :
    (sortSliceRangeEntries result.state.data call.ssa.toNat
      (call.na + call.nb)).toList = mergeHiTargetEntries lt call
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

/-- Functional portion proved against the untraced transcription.  Separating
this certificate from `MergeHiSafetyPost` keeps the reverse-loop induction
focused on whole-entry movement while the public join below identifies its
result with the actual traced execution by exact erasure. -/
structure MergeHiRawCorrectnessPost
    (lt : BoolComparator alpha)
    (call : MergeAtCall (Occurrence alpha) nu)
    (result : MergeHiResult (Occurrence alpha) nu) : Prop where
  resultEq : mergeHi? call.state call.ssa call.ssb call.na call.nb = some result
  exactRange :
    (sortSliceRangeEntries result.state.data call.ssa.toNat
      (call.na + call.nb)).toList = mergeHiTargetEntries lt call
  frame : EqualOutsideRange call.state.data result.state.data
    call.ssa.toNat (call.na + call.nb)

end CPythonListsort
