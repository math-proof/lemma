/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/MergeLoSafety.lean -/

module

public import Structure.CPythonListsort.Code.Assembly.MergeTracePrimitives.Part5
public import Structure.CPythonListsort.Code.Assembly.MergeGetmemRequestBound
public import Def.CPythonListsort.Code.Assembly.MergeGetmemStorageValid.Part2
public import Theorem.List.Atlas.CPythonListsort.Code.Assembly.GallopLeftSafety
public import Theorem.List.Atlas.CPythonListsort.Code.Assembly.GallopRightSafety
public import Def.CPythonListsort.Code.Assembly.MergeLoSafety.Part4
public import Structure.CPythonListsort.Code.Assembly.MergeTracePrimitives.Part4
public import Structure.CPythonListsort.MergeLoStableFrame.MergeLoStorageFrame.MergeLoMachineInvariant.MergeLoCorePost.EqResultExecutionSomeResult.EqReturnCodeResult0.EqFuelExhaustedResultFalse.MovementTraceSafeHasAccessAccessTraceMovementAccessOnlyMergeMovementFrameExecution.EqEraseExecutionReference.LeTempTotalSizeCellsAStateResult.TempStorageInvA_AllocedStateResult.Live.ValuesModeInvariantHasValuesA_DataStateResult.MergeLoStableFrameOriginStateResult.MergeLoStorageFrameOriginStateResult
/-!
# `merge_lo` lockstep safety

This module instruments the reviewed `merge_lo` transcription with the typed
main-data and temporary-storage primitives from `MergeTracePrimitives`.
Temporary gallops read their actual temporary backing directly; the
materialized `SortSlice` is used only as an untraced semantic bridge to the
reviewed evaluator.
-/
public section




namespace CPythonListsort

universe u v w

variable {κ : Type u} {ν : Type v}

namespace MergeLoStableFrame

namespace MergeLoStorageFrame

namespace MergeLoMachineInvariant

/-- Output of the call-site/allocation/initial-copy stage.  It packages the
facts later stages actually consume, including the invariant of the exact
machine installed by the transcription. -/
structure MergeLoInitialStage
    (pre : MergeState κ ν) (scanned i : Nat) (call : MergeAtCall κ ν)
    (copied : MergeState κ ν) : Prop where
  requestFacts : MergeGetmemRequestBoundFacts pre scanned i call.na call
  geometry : MergeAtSafetyGeometry pre scanned i call
  inputTempInvariant : TempStorageInv call.state.a call.state.alloced
  inputTempLive : call.state.a.Live
  inputValuesMode :
    SortSlice.ValuesModeInvariant call.state.a.hasValues call.state.data
  allocationPost : MergeGetmemStoragePost call.state
    (BitVec.ofNat 64 call.na) (mergeLoAllocated call)
  copyPost : TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess.MainToTempMemcpyPost
    (.lo .initialDataToTemp)
    mergeLoInitialDataToTempPermit call.na (mergeLoAllocated call).state copied
    0 call.ssa
  initialInvariant : MergeLoMachineInvariant (mergeLoAllocated call).state call.na
    (mergeLoEndIndex call) (mergeLoInitialMachine call copied)

/-- Output of the initial `B` move plus the complete lockstep tail. -/
structure MergeLoCoreStage (call : MergeAtCall κ ν)
    (copied : MergeState κ ν) (result : MergeLoResult κ ν) : Prop where
  corePost : MergeLoCorePost (mergeLoAllocated call).state call.na
    (mergeLoTracedAfterCopy call copied)
    (mergeLoReferenceAfterCopy call copied) result
  tempRead : (mergeLoTracedAfterCopy call copied).trace.HasTempAccess .read

end MergeLoMachineInvariant
end MergeLoStorageFrame
end MergeLoStableFrame
end CPythonListsort
