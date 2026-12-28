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
public import Structure.CPythonListsort.Code.Assembly.MergeMemcpyProvenance
public import Def.CPythonListsort.Code.Transcription.MergeHi.Part5
public import Def.CPythonListsort.Code.Transcription.Gallop.Part2
public import Structure.CPythonListsort.MergeHiResult.MergeState.Int.Bool
public import Def.CPythonListsort.Code.Assembly.MergeHiSafety.Part4
public import Def.CPythonListsort.Code.Assembly.MergeTracePrimitives.Part4
public import Structure.CPythonListsort.MergeHiStableFrame.MergeHiStorageFrame.MergeHiCursorInvariant.MergeHiSafetyPost.EqResultExecutionSomeResult.EqReturnCodeResult0.EqFuelExhaustedResultFalse.EqFuelExhaustedTraceExecutionFalse.allAccessesInBounds.tempPayloadAccessesLive.EqPushDepthsTraceExecution.EqMemoryEventsTraceExecution.EqEraseExecutionMergeHiOptionState_Ssa_Ssb_Na_NbCall.TempStorageInvA_AllocedStateResult.Live.EqSizeCellsA_ToNatAllocedStateResult.LeNbCallToNatAllocedStateResult.ValuesModeInvariantHasValuesA_DataStateResult.MergeHiStableFrameStateS.MergeAtSafetyGeometryPreScanned_Call.MergeGetmemRequestBoundFactsPreScanned_Nb_Call.TempStorageInvA_AllocedStateCall.Live.ValuesModeInvariantHasValuesA_DataStateCall.LtNb_NaCall.MergeGetmemStoragePostState_OfNat64Nb_MergeHiAllocatedCall.MergeHiStorageFrameStateS.ImpLeSPhysicalSlotsAState_DivPY_SSIZE_T_MAXPY_OBJECT_PTR_BYTES.MergeMemcpyCallsiteProvenanceContract.HasAccessTraceExecution.HasTempAccessTraceExecution.HasTempAccessTraceExecution.FunctionEqHasValuesAStateCallTrueHasAccessTraceExecution
public import Structure.CPythonListsort.MergeHiStableFrame.MergeHiStorageFrame.MergeHiCursorInvariant.MergeHiCorePost.EqResultExecutionSomeResult.EqReturnCodeResult0.EqFuelExhaustedResultFalse.MovementTraceSafeExecution.EqEraseExecutionReference.TempStorageInvA_AllocedStateResult.Live.LeRequestToNatAllocedStateResult.ValuesModeInvariantHasValuesA_DataStateResult.MergeHiStableFrameOriginStateResult.MergeHiStorageFrameOriginStateResult
public import Def.CPythonListsort.Code.Assembly.MergeHiSafety
public import Structure.CPythonListsort.MergeHiStableFrame.MergeHiStorageFrame.MergeHiCursorInvariant.MergeHiObservablePost.MergeHiCorePostStateMergeHiAllocatedCall_MergeHiTracedOptionState_Ssa_Ssb_Na_Nb_MergeHiOption.MergeMemcpyCallsiteProvenanceContract.HasAccessTraceMergeHiTracedOptionState_Ssa_Ssb_Na_NbCall.HasTempAccessTraceMergeHiTracedOptionState_Ssa_Ssb_Na_NbCall.HasTempAccessTraceMergeHiTracedOptionState_Ssa_Ssb_Na_NbCall.FunctionEqHasValuesAState_TrueHasAccessTraceMergeHiTracedOption_Ssa_Ssb_Na_NbCall
public import Theorem.CPythonListsort.Code.Assembly.MergeHiSafety.Part4
public import Theorem.CPythonListsort.Code.Assembly.MergeHiSafety.Helpers
/-!
# `merge_hi` traced execution and safety

This module instruments the right-to-left merge directly.  Its evaluator does
not run `mergeHi?` and attach a second, decorative trace: every state transition
is produced by the typed operation that emits its access events.  The three
`memcpy` paths retain their exact source call-site tag and distinct-backing
permit, main-data block movement uses the overlap-safe traced `memmove`, and
temporary gallops read their live storage through `GallopKeySource.temporary`.
-/


public section

namespace CPythonListsort

universe u v

variable {κ : Type u} {ν : Type v}

namespace MergeHiStableFrame

namespace MergeHiStorageFrame

namespace MergeHiCursorInvariant

/-- Safety of the concrete `merge_hi` continuation selected by `merge_at`.
All cursor geometry, allocation admissibility, positivity, word bounds, and
backward-sentinel arithmetic are derived from the pending layout and the
actual preparation equation. -/
public theorem mergeHi_safe
    (pre : MergeState κ ν) (scanned i : Nat) (call : MergeAtCall κ ν)
    (hlayout : PendingLayout pre scanned)
    (hmax : pre.listlen.toNat ≤ PY_LIST_MAX)
    (hprepare : prepareMergeAt? pre i = some (.mergeHi call))
    (hInv : TempStorageInv pre.a pre.alloced)
    (hLive : pre.a.Live)
    (hMode : SortSlice.ValuesModeInvariant pre.a.hasValues pre.data) :
    ∃ result, MergeHiSafetyPost pre scanned i call
      (mergeHiTraced? call.state call.ssa call.ssb call.na call.nb) result := by
  rcases mergeHi_prepare hlayout hmax hprepare hInv hLive
      hMode with ⟨copied, forced, hprepared⟩
  rcases mergeHi_lockstep pre scanned i call copied forced hprepared with
    ⟨result, hlockstep⟩
  have hobservable := mergeHi_observables pre scanned i call copied forced
    result hprepared hlockstep
  have hcore := hobservable.core
  have hlogical := TempStorageInv.cells_size_eq hcore.tempInvariant
    hcore.tempLive
  have hphysicalBound :
      call.state.a.physicalSlots ≤ PY_SSIZE_T_MAX / PY_OBJECT_PTR_BYTES →
        result.state.a.physicalSlots ≤
          PY_SSIZE_T_MAX / PY_OBJECT_PTR_BYTES := by
    intro hbefore
    rw [hcore.storageFrame.physicalSlots_eq]
    rcases hprepared.allocation.outcome with hreuse | hgrown
    · rw [hprepared.allocation.reuseAccounting hreuse]
      exact hbefore
    · exact (hprepared.allocation.growthAccounting hgrown).2.2.2.2
  exact ⟨result,
    { resultEq := hcore.resultEq
      returnCode := hcore.returnCode
      resultFuel := hcore.resultFuel
      traceFuel := hcore.traceSafe.fuel
      accessesInBounds := hcore.traceSafe.bounds
      tempAccessesLive := hcore.traceSafe.tempLive
      noPushes := hcore.traceSafe.noPushes
      noMemoryEvents := mergeHiTraced_memoryEvents_empty
      exactErasure := hcore.exactErasure
      tempInvariant := hcore.tempInvariant
      tempLive := hcore.tempLive
      logicalCapacity := hlogical
      requestFits := hcore.requestFits
      valuesMode := hcore.valuesMode
      stableFrame := (MergeHiStableFrame.of_getmem (post := hprepared.allocation)).trans hcore.stableFrame
      geometry := hprepared.geometry
      requestFacts := hprepared.requestFacts
      inputTempInvariant := hprepared.inputTempInvariant
      inputTempLive := hprepared.inputTempLive
      inputValuesMode := hprepared.inputValuesMode
      directionalDispatch := hprepared.directionalDispatch
      allocationPost := hprepared.allocation
      postGetmemStorageFrame := hcore.storageFrame
      physicalSlotsBound := hphysicalBound
      memcpyProvenance := hobservable.memcpyProvenance
      inputKeyEvent := hobservable.inputKeyEvent
      tempWriteEvent := hobservable.tempWriteEvent
      tempReadEvent := hobservable.tempReadEvent
      synchronizedValuesEvent := hobservable.synchronizedValuesEvent }⟩

end MergeHiCursorInvariant
end MergeHiStorageFrame
end MergeHiStableFrame
end CPythonListsort
