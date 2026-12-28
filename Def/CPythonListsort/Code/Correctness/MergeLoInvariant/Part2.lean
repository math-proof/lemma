/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/MergeLoInvariant.lean -/

module

public import Def.CPythonListsort.Code.Assembly.GallopCorrectness
public import Def.CPythonListsort.Code.Assembly.MergeTracePrimitives.Part6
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
public import Def.CPythonListsort.Code.Assembly.MergeLoSafety.Part4
public import Def.CPythonListsort.Code.Assembly.MergeTracePrimitives.Part2
public import Def.CPythonListsort.Code.Assembly.MergeTracePrimitives.Part4
public import Structure.CPythonListsort.Code.Transcription.MergeState.Part3
public import Structure.CPythonListsort.TempRangeInBounds.MergeMovementFrame.EqMinGallopS.EqListlenS.EqBasekeysS.EqSizeSEntriesData.EqSizeSCellsA.EqBackingSA.EqHasValuesSA.EqAllocedS.EqPendingS.EqKeyCompareS.EqMrCurrentS.EqMrES.EqMrMaskS
public import Structure.CPythonListsort.Code.Assembly.AccessTrace.Part7
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part5
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part6
public import Structure.CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess.MovementTraceSafe.EqFuelExhaustedTraceExecutionFalse.EqPushDepthsTraceExecution.allAccessesInBounds.tempPayloadAccessesLive
public import Structure.CPythonListsort.Code.Assembly.MergeMemcpyProvenance
public import Structure.CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess.MainToTempMemcpyPost.EqResultMainToTempMemcpyTracedOptionSitePermitCountStateTempDstMainSrcSomeResult.MovementTraceSafeMainToTempMemcpyTracedOptionSitePermitCountStateTempDstMainSrc.EqEraseMainToTempMemcpyTracedOptionSitePermitCount_TempDst_MainToTempMemcpyOption_State_MainSrc.MergeMovementFrameStateResult.TempStorageInvA_AllocedResult.Live.ValuesModeInvariantHasValuesA_DataResult.TempRangeInitializedAResultTempDstCount.TempRangeValuesModeAResultTempDstCount.Distinct.MergeMemcpyCallsiteProvenanceContract.EqAccessesTraceMainToTempMemcpyTracedOptionSite_Count_TempDst_AppendAccessesTraceMainToTempKeysTracedOption_Permit_State_MainSrcIteHasValuesA_AccessesTraceMainToTempValuesPhaseTracedOption.FunctionLt0CountHasAccessTraceMainToTempMemcpyTracedOptionSitePermit_StateTempDstMainSrc.FunctionLt0CountHasTempAccessTraceMainToTempMemcpyTracedOptionSitePermit_StateTempDstMainSrc.FunctionLt0CountFunctionEqHasValuesA_TrueHasAccessTraceMainToTempMemcpyTracedOptionSitePermit_StateTempDstMainSrc.ImpLt0CountNeAccessesTraceMainToTempMemcpyTracedOptionSitePermit_StateTempDstMainSrc
public import Structure.CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess.TempToMainMemcpyPost.EqResultTempToMainMemcpyTracedOptionSitePermitCountStateMainDstTempSrcSomeResult.MovementTraceSafeTempToMainMemcpyTracedOptionSitePermitCountStateMainDstTempSrc.EqEraseTempToMainMemcpyTracedOptionSitePermitCount_MainDst_TempToMainMemcpyOption_State_TempSrc.MergeMovementFrameStateResult.TempStorageInvA_AllocedResult.Live.ValuesModeInvariantHasValuesA_DataResult.TempRangeInitializedAResultTempSrcCount.TempRangeValuesModeAResultTempSrcCount.Distinct.MergeMemcpyCallsiteProvenanceContract.EqAccessesTraceTempToMainMemcpyTracedOptionSite_Count_MainDst_AppendAccessesTraceTempToMainKeysTracedOption_Permit_State_TempSrcIteHasValuesA_AccessesTraceTempToMainValuesPhaseTracedOption.FunctionLt0CountHasTempAccessTraceTempToMainMemcpyTracedOptionSitePermit_StateMainDstTempSrc.FunctionLt0CountHasAccessTraceTempToMainMemcpyTracedOptionSitePermit_StateMainDstTempSrc.FunctionLt0CountFunctionEqHasValuesA_TrueHasAccessTraceTempToMainMemcpyTracedOptionSitePermit_StateMainDstTempSrc.ImpLt0CountNeAccessesTraceTempToMainMemcpyTracedOptionSitePermit_StateMainDstTempSrc
public import Structure.CPythonListsort.MergeLoStableFrame.MergeLoStorageFrame.MergeLoMachineInvariant.MergeLoCorePost.EqResultExecutionSomeResult.EqReturnCodeResult0.EqFuelExhaustedResultFalse.MovementTraceSafeHasAccessAccessTraceMovementAccessOnlyMergeMovementFrameExecution.EqEraseExecutionReference.LeTempTotalSizeCellsAStateResult.TempStorageInvA_AllocedStateResult.Live.ValuesModeInvariantHasValuesA_DataStateResult.MergeLoStableFrameOriginStateResult.MergeLoStorageFrameOriginStateResult
public import Structure.CPythonListsort.MergeLoStableFrame.MergeLoStorageFrame.MergeLoMachineInvariant.MergeLoInitialStage.MergeGetmemRequestBoundFactsPreScanned_Na_Call.MergeAtSafetyGeometryPreScanned_Call.TempStorageInvA_AllocedStateCall.Live.ValuesModeInvariantHasValuesA_DataStateCall.MergeGetmemStoragePostState_OfNat64Na_MergeLoAllocatedCall.MainToTempMemcpyPostHasAccessAccessTraceMovementAccessOnlyMergeMovementFrameLo_MergeLoInitialDataToTempPermitNa_StateMergeLoAllocated_Copied0SsaCall.MergeLoMachineInvariantStateMergeLoAllocatedCallNa_MergeLoEndIndex_MergeLoInitialMachine_Copied
public import Structure.CPythonListsort.MergeLoStableFrame.MergeLoStorageFrame.MergeLoMachineInvariant.MergeLoCoreStage.MergeLoCorePostStateMergeLoAllocated_Na_MergeLoTracedAfterCopyCall_MergeLoReferenceAfterCopy_CopiedResult.HasTempAccessTraceMergeLoTracedAfterCopyCallCopied
public import Structure.CPythonListsort.Code.Correctness.MergeSemanticPre
public import Def.CPythonListsort.Code.Correctness.MergeMovementCorrectness.Part2
public import Def.CPythonListsort.Code.Correctness.SortSliceRange
public import Def.CPythonListsort.Code.Correctness.StableMerge
public import Abbrev.CPythonListsort.Code.Correctness.MergeLoInvariant

@[expose] public section

/-!
# Semantic invariant for `merge_lo`

The reviewed safety invariant describes cursor geometry and storage validity.
This separate correctness invariant fixes immutable snapshots of the two
trimmed input runs and relates the emitted prefix, the live temporary suffix,
and the live main-data suffix to one shared stable-merge target.  Keeping this
layer separate prevents correctness-only order hypotheses from leaking into
the arbitrary-comparator safety theorem.
-/


namespace CPythonListsort

universe u v

variable {alpha : Type u} {nu : Type v}

/-- Number of entries already emitted by a live forward cursor. -/
def mergeLoEmittedCount (call : MergeAtCall (Occurrence alpha) nu)
    (machine : MergeLoMachine (Occurrence alpha) nu) : Nat :=
  call.na + call.nb - (machine.na + machine.nb)

/-- Entries already emitted at the beginning of the affected main range. -/
def mergeLoEmittedEntries (call : MergeAtCall (Occurrence alpha) nu)
    (machine : MergeLoMachine (Occurrence alpha) nu) :
    List (SortSliceEntry (Occurrence alpha) nu) :=
  (sortSliceRangeEntries machine.state.data call.ssa.toNat
    (mergeLoEmittedCount call machine)).toList

/-- Exact logical contents of the active temporary A suffix. -/
def MergeLoTempSuffixMatches
    (storage : TempStorage (Occurrence alpha) nu)
    (left : List (SortSliceEntry (Occurrence alpha) nu))
    (source count : Nat) : Prop :=
  source + count ≤ left.length ∧
    ∀ i, i < count →
      mergeLoTempRead? storage (source + i) = left[source + i]?

/-- Exact logical contents of the active main-data B suffix. -/
def MergeLoMainSuffixMatches
    (data : SortSlice (Occurrence alpha) nu)
    (right : List (SortSliceEntry (Occurrence alpha) nu))
    (source : Int) (consumed count : Nat) : Prop :=
  consumed + count ≤ right.length ∧
    ∀ i, i < count →
      data.read? (source + Int.ofNat i) = right[consumed + i]?

end CPythonListsort
