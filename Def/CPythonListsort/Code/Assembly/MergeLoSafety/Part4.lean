/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/MergeLoSafety.lean -/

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
public import Theorem.List.Atlas.CPythonListsort.Code.Assembly.GallopLeftSafety
public import Theorem.List.Atlas.CPythonListsort.Code.Assembly.GallopRightSafety
public import Def.CPythonListsort.Code.Assembly.MergeTracePrimitives.Part4
public import Structure.CPythonListsort.Code.Assembly.MergeLoSafety
public import Def.CPythonListsort.Code.Assembly.MergeLoSafety.Part3
public import Structure.CPythonListsort.MergeLoStableFrame.MergeLoStorageFrame.MergeLoMachineInvariant.MergeLoSafetyPost.EqResultExecutionSomeResult.EqReturnCodeResult0.EqFuelExhaustedResultFalse.EqFuelExhaustedTraceExecutionFalse.allAccessesInBounds.tempPayloadAccessesLive.EqPushDepthsTraceExecution.EqMemoryEventsTraceExecution.EqEraseExecutionMergeLoOptionState_Ssa_Ssb_Na_NbCall.TempStorageInvA_AllocedStateResult.Live.EqSizeCellsA_ToNatAllocedStateResult.LeNaCallToNatAllocedStateResult.ValuesModeInvariantHasValuesA_DataStateResult.MergeLoStableFrameStateS.MergeAtSafetyGeometryPreScanned_Call.MergeGetmemRequestBoundFactsPreScanned_Na_Call.TempStorageInvA_AllocedStateCall.Live.ValuesModeInvariantHasValuesA_DataStateCall.MergeGetmemStoragePostState_OfNat64Na_MergeLoAllocatedCall.MergeLoStorageFrameStateS.ImpLeSPhysicalSlotsAState_DivPY_SSIZE_T_MAXPY_OBJECT_PTR_BYTES.MergeMemcpyCallsiteProvenanceContract.HasAccessTraceExecution.HasTempAccessTraceExecution.HasTempAccessTraceExecution.FunctionEqHasValuesAStateCallTrueHasAccessTraceExecution

@[expose] public section

/-!
# `merge_lo` lockstep safety

This module instruments the reviewed `merge_lo` transcription with the typed
main-data and temporary-storage primitives from `MergeTracePrimitives`.
Temporary gallops read their actual temporary backing directly; the
materialized `SortSlice` is used only as an untraced semantic bridge to the
reviewed evaluator.
-/


namespace CPythonListsort
open AccessTrace

universe u v w

variable {κ : Type u} {ν : Type v}

namespace MergeLoStableFrame

namespace MergeLoStorageFrame

namespace MergeLoMachineInvariant

/-! ## Staged public-proof assembly -/

/-- Initial machine installed after the left run has been copied to temporary
storage. -/
def mergeLoInitialMachine (call : MergeAtCall κ ν)
    (state : MergeState κ ν) : MergeLoMachine κ ν :=
  { state := state
    dest := call.ssa
    aPos := 0
    bPos := call.ssb
    na := call.na
    nb := call.nb
    minGallop := state.min_gallop }

/-- Exclusive end of the right input run, fixed throughout `merge_lo`. -/
def mergeLoEndIndex (call : MergeAtCall κ ν) : Int :=
  call.ssb + Int.ofNat call.nb

/-- The post-initial-move traced continuation. -/
def mergeLoTracedTail (call : MergeAtCall κ ν)
    (machine : MergeLoMachine κ ν) : TraceResult (MergeLoResult κ ν) :=
  if machine.nb = 0 then
    mergeLoSucceedTraced? machine
  else if machine.na = 1 then
    mergeLoCopyBTraced? machine
  else
    mergeLoLoopTraced? (call.na + call.nb + 1) machine (.ordinary 0 0)

/-- Erased counterpart of `mergeLoTracedTail`. -/
def mergeLoReferenceTail (call : MergeAtCall κ ν)
    (machine : MergeLoMachine κ ν) : Option (MergeLoResult κ ν) :=
  if machine.nb = 0 then
    mergeLoSucceed? machine
  else if machine.na = 1 then
    mergeLoCopyB? machine
  else
    mergeLoLoop? (call.na + call.nb + 1) machine (.ordinary 0 0)

/-- The full continuation after the initial main-to-temporary bulk copy. -/
def mergeLoTracedAfterCopy (call : MergeAtCall κ ν)
    (state : MergeState κ ν) : TraceResult (MergeLoResult κ ν) :=
  (mergeLoCopyBIncrTraced? (mergeLoInitialMachine call state)).bind
    (mergeLoTracedTail call)

/-- Erased counterpart of `mergeLoTracedAfterCopy`. -/
def mergeLoReferenceAfterCopy (call : MergeAtCall κ ν)
    (state : MergeState κ ν) : Option (MergeLoResult κ ν) :=
  (mergeLoCopyBIncr? (mergeLoInitialMachine call state)).bind
    (mergeLoReferenceTail call)

end MergeLoMachineInvariant
end MergeLoStorageFrame
end MergeLoStableFrame
end CPythonListsort
