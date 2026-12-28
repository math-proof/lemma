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
public import Def.CPythonListsort.Code.Assembly.MergeMemoryLifecycle
/-!
# Semantic validation for the real merge-memory trace

`AccessTrace` deliberately stores raw, type-erased observations.  This module
states the propositions those observations must satisfy.  None of the
predicates below changes the evaluator or manufactures a reachability
relation: later assembly theorems apply them to the literal `memoryEvents`
field returned by `listSortImplTraced?`.
-/
public section




namespace CPythonListsort

universe u v

namespace MergeMemoryCallEvent

/-- All semantic facts required of one actual directional merge record. -/
structure Valid (mode : Bool) (call : MergeMemoryCallEvent) : Prop where
  beforeActive : call.before.ActiveCore mode
  getmemActive : call.afterGetmem.ActiveCore mode
  afterMergeActive : call.afterMerge.ActiveCore mode
  requestWord : call.request = BitVec.ofNat 64 (min call.na call.nb)
  requestNonnegative : call.request.Nonnegative
  directionalRequest :
    (call.direction = .lo ∧ call.request.toNat = call.na ∧
      call.na ≤ call.nb) ∨
    (call.direction = .hi ∧ call.request.toNat = call.nb ∧
      call.nb < call.na)
  trimmingOnlyShrinks :
    call.na + call.nb ≤
      call.sourceLeftLength.toNat + call.sourceRightLength.toNat
  sourceRunsWithinList :
    call.sourceLeftLength.toNat + call.sourceRightLength.toNat ≤
      call.listlen.toNat
  smallerHalf :
    call.request.toNat ≤ (call.na + call.nb) / 2 ∧
      (call.na + call.nb) / 2 ≤ call.listlen.toNat / 2
  keyedLimit : call.before.hasValues = true →
    call.before.allocationLimit =
        PY_SSIZE_T_MAX / PY_OBJECT_PTR_BYTES / 2 ∧
      PY_SSIZE_T_MAX / PY_OBJECT_PTR_BYTES / 2 = 2 ^ 59 - 1
  unkeyedLimit : call.before.hasValues = false →
    call.before.allocationLimit =
        PY_SSIZE_T_MAX / PY_OBJECT_PTR_BYTES ∧
      PY_SSIZE_T_MAX / PY_OBJECT_PTR_BYTES = 2 ^ 60 - 1
  requestWithinLimit : call.request.toNat ≤ call.before.allocationLimit
  getmem : MergeMemorySnapshot.GetmemValid call
  neverGuardRejected : call.outcome ≠ .guardRejected
  requestFits : call.request.toNat ≤ call.afterGetmem.alloced.toNat
  keySlots : ∀ i, i < call.request.toNat →
    i < call.afterGetmem.physicalSlots
  valueSlots : call.before.hasValues = true →
    ∀ i, i < call.request.toNat →
      call.afterGetmem.alloced.toNat + i <
        call.afterGetmem.physicalSlots
  mergeStorageFrame : MergeMemorySnapshot.MergeStorageFrame call
  /-- Reuse preserves an already-established bound; growth establishes it
  from the exact allocation guard. -/
  physicalBoundPreserved : call.before.PhysicalBound →
    call.afterGetmem.PhysicalBound ∧ call.afterMerge.PhysicalBound

end MergeMemoryCallEvent
end CPythonListsort
