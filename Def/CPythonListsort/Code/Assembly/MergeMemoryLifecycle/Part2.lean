/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/MergeMemoryLifecycle.lean -/

module

public import Structure.CPythonListsort.Code.Assembly.MergeGetmemRequestBound
public import Def.CPythonListsort.Code.Assembly.MergeGetmemStorageValid.Part2
public import Def.CPythonListsort.Code.Assembly.MergeMemcpyProvenance
public import Def.CPythonListsort.Code.Assembly.MergeTracePrimitives.Part6
public import Def.CPythonListsort.Code.Transcription.MergeHi.Part4
public import Def.CPythonListsort.Code.Transcription.TempStorageInvariant
public import Def.CPythonListsort.Code.Assembly.SortSliceSafety
public import Def.CPythonListsort.Code.Transcription.SortSlice.Part5
public import Structure.CPythonListsort.Code.Transcription.MergeHi
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part8
public import Structure.CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess.MainDataCopyDecrPost.EqResultMainDataCopyDecrTracedOptionStateDstSrcSomeResult.MovementTraceSafeMainDataCopyDecrTracedOptionStateDstSrc.EqEraseMainDataCopyDecrTracedOption_Dst_MergeHiCopyDataDecrOptionState_Src.MergeMovementFrameStateS.TempStorageInvA_AllocedStateResult.Live.ValuesModeInvariantHasValuesA_DataStateResult.EqDstResultSubDst1.EqSrcResultSubSrc1
public import Structure.CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess.MainDataMemmovePost.EqResultMainDataMemmoveTracedOptionStateDstSrcCountSomeResult.MovementTraceSafeMainDataMemmoveTracedOptionStateDstSrcCount.EqEraseMainDataMemmoveTracedOptionState_Src_MainDataMemmoveOption_Dst_Count.MergeMovementFrameStateResult.TempStorageInvA_AllocedResult.Live.ValuesModeInvariantHasValuesA_DataResult.EqAccessesTraceMainDataMemmoveTracedOptionStateDstSrcCount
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
public import Theorem.CPythonListsort.Code.Assembly.MergeHiSafety.Part5
public import Structure.CPythonListsort.Code.Assembly.MergeMemoryLifecycle

@[expose] public section

/-!
# Semantic validation for the real merge-memory trace

`AccessTrace` deliberately stores raw, type-erased observations.  This module
states the propositions those observations must satisfy.  None of the
predicates below changes the evaluator or manufactures a reachability
relation: later assembly theorems apply them to the literal `memoryEvents`
field returned by `listSortImplTraced?`.
-/


namespace CPythonListsort

universe u v

namespace MergeMemoryCallEvent

/-- The stronger per-call projection used once the initializer's physical
bound has been threaded to this call site. -/
def Bounded (call : MergeMemoryCallEvent) : Prop :=
  call.before.PhysicalBound ∧ call.afterGetmem.PhysicalBound ∧
    call.afterMerge.PhysicalBound ∧
    ∀ freed ∈ call.intermediateFree, freed.PhysicalBound

end MergeMemoryCallEvent

namespace MergeMemoryEvent

/-- Exact snapshot-level cleanup contract, including the intentional stale
metadata exception for released heap storage. -/
def CleanupValid (mode : Bool) (before after : MergeMemorySnapshot) : Prop :=
  before.ActiveCore mode ∧ after.StorageInv ∧ after.ValuesMode mode ∧
    MergeMemorySnapshot.IsFreedFrom before after

/-- Semantic validity of a raw event. -/
def Valid (mode : Bool) : MergeMemoryEvent → Prop
  | .initial snapshot => snapshot.ActiveCore mode
  | .mergeCall call => call.Valid mode
  | .cleanup before after => CleanupValid mode before after

/-- The state entering an event. -/
def start : MergeMemoryEvent → MergeMemorySnapshot
  | .initial snapshot => snapshot
  | .mergeCall call => call.before
  | .cleanup before _ => before

/-- The state leaving an event. -/
def finish : MergeMemoryEvent → MergeMemorySnapshot
  | .initial snapshot => snapshot
  | .mergeCall call => call.afterMerge
  | .cleanup _ after => after

end MergeMemoryEvent

namespace AccessTrace

/-- Consecutive directional call records form one real storage-state path.
The endpoints are explicit, so a list with no calls can describe only an
unchanged memory snapshot; no fabricated gap can be hidden between calls. -/
def MergeMemoryCallChain :
    MergeMemorySnapshot → List MergeMemoryCallEvent →
      MergeMemorySnapshot → Prop
  | start, [], final => start = final
  | start, call :: calls, final =>
      call.before = start ∧ MergeMemoryCallChain call.afterMerge calls final

/-- Every event in the literal trace is semantically valid in the initialized
values mode. -/
def memoryEventsValid (mode : Bool) (trace : AccessTrace) : Prop :=
  ∀ event ∈ trace.memoryEvents, event.Valid mode

/-- A helper trace contains directional calls only; initialization and final
cleanup are owned exclusively by the top-level evaluator. -/
def onlyMergeMemoryEvents (trace : AccessTrace) : Prop :=
  ∀ event ∈ trace.memoryEvents, ∃ call, event = .mergeCall call

/-- All directional records in a trace carry the selected-platform physical
bound at every retained active boundary. -/
def mergeMemoryEventsBounded (trace : AccessTrace) : Prop :=
  ∀ event ∈ trace.memoryEvents,
    match event with
    | .mergeCall call => call.Bounded
    | _ => True

/-- A helper trace is exactly a continuous sequence of directional calls from
one concrete memory snapshot to another. -/
def MergeMemorySegment (start final : MergeMemorySnapshot)
    (trace : AccessTrace) : Prop :=
  ∃ calls : List MergeMemoryCallEvent,
    trace.memoryEvents = calls.map MergeMemoryEvent.mergeCall ∧
      MergeMemoryCallChain start calls final

/-- The trace segment produced from an active listsort state through its exit
contains a continuous sequence of real merge calls followed by exactly one
terminal cleanup.  Initialization is added only by `listSortImplTraced?`. -/
def MergeMemoryTail (start final : MergeMemorySnapshot)
    (trace : AccessTrace) : Prop :=
  ∃ (calls : List MergeMemoryCallEvent)
      (cleanupBefore : MergeMemorySnapshot),
    trace.memoryEvents =
      calls.map MergeMemoryEvent.mergeCall ++
        [.cleanup cleanupBefore final] ∧
      MergeMemoryCallChain start calls cleanupBefore

/-- Exact top-level shape: one initializer, zero or more directional calls,
and one terminal cleanup.  `events` is the evaluator's literal trace field;
there is no separately supplied history which could omit a call. -/
def MergeMemoryLifecycle (mode : Bool)
    (initial final : MergeMemorySnapshot) (trace : AccessTrace) : Prop :=
  ∃ (calls : List MergeMemoryCallEvent)
      (cleanupBefore : MergeMemorySnapshot),
    trace.memoryEvents =
      .initial initial ::
        (calls.map MergeMemoryEvent.mergeCall ++
          [.cleanup cleanupBefore final]) ∧
    MergeMemoryCallChain initial calls cleanupBefore ∧
    initial.ActiveCore mode ∧
    (∀ call ∈ calls, call.Valid mode) ∧
    (∀ call ∈ calls, call.Bounded) ∧
    MergeMemoryEvent.CleanupValid mode cleanupBefore final

end AccessTrace
end CPythonListsort
