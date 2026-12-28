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
public import Def.CPythonListsort.Code.Transcription.TempStorageInvariant
public import Def.CPythonListsort.Code.Assembly.SortSliceSafety
public import Def.CPythonListsort.Code.Transcription.SortSlice.Part5
public import Structure.CPythonListsort.Code.Transcription.MergeHi
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part8
public import Structure.CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess.MainDataCopyDecrPost.EqResultMainDataCopyDecrTracedOptionStateDstSrcSomeResult.MovementTraceSafeMainDataCopyDecrTracedOptionStateDstSrc.EqEraseMainDataCopyDecrTracedOption_Dst_MergeHiCopyDataDecrOptionState_Src.MergeMovementFrameStateS.TempStorageInvA_AllocedStateResult.Live.ValuesModeInvariantHasValuesA_DataStateResult.EqDstResultSubDst1.EqSrcResultSubSrc1
public import Structure.CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess.MainDataMemmovePost.EqResultMainDataMemmoveTracedOptionStateDstSrcCountSomeResult.MovementTraceSafeMainDataMemmoveTracedOptionStateDstSrcCount.EqEraseMainDataMemmoveTracedOptionState_Src_MainDataMemmoveOption_Dst_Count.MergeMovementFrameStateResult.TempStorageInvA_AllocedResult.Live.ValuesModeInvariantHasValuesA_DataResult.EqAccessesTraceMainDataMemmoveTracedOptionStateDstSrcCount
public import Structure.CPythonListsort.Code.Assembly.MergeGetmemRequestBound
public import Def.CPythonListsort.Code.Assembly.MergeGetmemStorageValid.Part2
public import Def.CPythonListsort.Code.Assembly.MergeHiSafety
public import Def.CPythonListsort.Code.Transcription.MergeHi.Part4
public import Def.CPythonListsort.Code.Transcription.MergeHi.Part5

@[expose] public section

/-!
# `merge_hi` traced execution and safety

This module instruments the right-to-left merge directly.  Its evaluator does
not run `mergeHi?` and attach a second, decorative trace: every state transition
is produced by the typed operation that emits its access events.  The three
`memcpy` paths retain their exact source call-site tag and distinct-backing
permit, main-data block movement uses the overlap-safe traced `memmove`, and
temporary gallops read their live storage through `GallopKeySource.temporary`.
-/


namespace CPythonListsort

universe u v

open AccessTrace

variable {κ : Type u} {ν : Type v}

namespace MergeHiStableFrame

namespace MergeHiStorageFrame

namespace MergeHiCursorInvariant

/-! ## Staged proof of the public contract -/

/-- Cursor immediately before CPython's forced first copy from the left run. -/
def mergeHiFullCursor (call : MergeAtCall κ ν)
    (copied : MergeState κ ν) : MergeHiCursor κ ν :=
  { state := copied
    dest := call.ssb + Int.ofNat (call.nb - 1)
    ssa := call.ssa + Int.ofNat (call.na - 1)
    ssb := Int.ofNat (call.nb - 1)
    basea := call.ssa
    na := call.na
    nb := call.nb
    minGallop := copied.min_gallop
    phase := .straight 0 0 }

/-- Cursor passed to the recursive phase machine after the forced first copy. -/
def mergeHiInitialCursor (call : MergeAtCall κ ν)
    (forced : MergeHiDataCursorResult κ ν) : MergeHiCursor κ ν :=
  { state := forced.state
    dest := forced.dst
    ssa := forced.src
    ssb := Int.ofNat (call.nb - 1)
    basea := call.ssa
    na := call.na - 1
    nb := call.nb
    minGallop := forced.state.min_gallop
    phase := .straight 0 0 }

/-- Traced continuation following the forced first copy. -/
def mergeHiTracedTail (call : MergeAtCall κ ν)
    (item : MergeHiDataCursorResult κ ν) : TraceResult (MergeHiResult κ ν) :=
  mergeHiLoopTraced? (call.na + call.nb) (mergeHiInitialCursor call item)

/-- Reviewed untraced continuation corresponding to `mergeHiTracedTail`. -/
def mergeHiReferenceTail (call : MergeAtCall κ ν)
    (item : MergeHiDataCursorResult κ ν) : Option (MergeHiResult κ ν) :=
  mergeHiLoop? (call.na + call.nb) (mergeHiInitialCursor call item)

/-- Traced entry continuation following the initial main-to-temporary copy. -/
def mergeHiTracedAfterCopy (call : MergeAtCall κ ν)
    (state : MergeState κ ν) : TraceResult (MergeHiResult κ ν) :=
  (mergeHiCopyDataDecrTraced? state
    (call.ssb + Int.ofNat (call.nb - 1))
    (call.ssa + Int.ofNat (call.na - 1))).bind (mergeHiTracedTail call)

/-- Untraced entry continuation corresponding to `mergeHiTracedAfterCopy`. -/
def mergeHiReferenceAfterCopy (call : MergeAtCall κ ν)
    (state : MergeState κ ν) : Option (MergeHiResult κ ν) :=
  (mergeHiCopyDataDecr? state
    (call.ssb + Int.ofNat (call.nb - 1))
    (call.ssa + Int.ofNat (call.na - 1))).bind (mergeHiReferenceTail call)

end MergeHiCursorInvariant
end MergeHiStorageFrame
end MergeHiStableFrame
end CPythonListsort
