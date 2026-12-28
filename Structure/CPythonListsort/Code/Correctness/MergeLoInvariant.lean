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
public import Def.CPythonListsort.Code.Assembly.MergeLoSafety.Part3
public import Structure.CPythonListsort.Code.Correctness.MergeSemanticPre
public import Def.CPythonListsort.Code.Correctness.MergeMovementCorrectness.Part2
public import Def.CPythonListsort.Code.Correctness.SortSliceRange
public import Def.CPythonListsort.Code.Correctness.StableMerge
public import Def.CPythonListsort.Code.Correctness.MergeLoInvariant.Part2
/-!
# Semantic invariant for `merge_lo`

The reviewed safety invariant describes cursor geometry and storage validity.
This separate correctness invariant fixes immutable snapshots of the two
trimmed input runs and relates the emitted prefix, the live temporary suffix,
and the live main-data suffix to one shared stable-merge target.  Keeping this
layer separate prevents correctness-only order hypotheses from leaking into
the arbitrary-comparator safety theorem.
-/
public section




namespace CPythonListsort

open MergeLoStableFrame.MergeLoStorageFrame.MergeLoMachineInvariant

universe u v

variable {alpha : Type u} {nu : Type v}

/-- Functional invariant of every live `merge_lo` machine.

The decomposition is deliberately stated against immutable whole-entry lists.
It therefore pins key/payload pairing as well as sortedness and stability.
`lastStrict` is the correctness form of the trimmed right-end sentinel used by
the `na = 1` tail. -/
structure MergeLoSemanticMachineInvariant
    (lt : BoolComparator alpha)
    (call : MergeAtCall (Occurrence alpha) nu)
    (machine : MergeLoMachine (Occurrence alpha) nu) : Prop where
  safety : MergeLoStableFrame.MergeLoStorageFrame.MergeLoMachineInvariant (mergeLoAllocated call).state call.na
    (call.ssb + Int.ofNat call.nb) machine
  comparator : machine.state.key_compare = occurrenceComparator lt
  leftCount : machine.na ≤ call.na
  rightCount : machine.nb ≤ call.nb
  leftPositive : 0 < machine.na
  tempActive :
    MergeLoTempSuffixMatches machine.state.a (mergeLoLeftEntries call)
      machine.aPos machine.na
  mainActive :
    MergeLoMainSuffixMatches machine.state.data (mergeLoRightEntries call)
      machine.bPos (call.nb - machine.nb) machine.nb
  emittedTarget :
    mergeLoEmittedEntries call machine =
      (mergeLoTargetEntries lt call).take (mergeLoEmittedCount call machine)
  remainingTarget :
    stableEntryMerge lt
        ((mergeLoLeftEntries call).drop machine.aPos)
        ((mergeLoRightEntries call).drop (call.nb - machine.nb)) =
      (mergeLoTargetEntries lt call).drop (mergeLoEmittedCount call machine)
  frame :
    EqualOutsideRange call.state.data machine.state.data
      call.ssa.toNat (call.na + call.nb)
  lastStrict : machine.nb > 0 →
    ∃ lastLeft lastRight,
      mergeLoTempRead? machine.state.a
          (machine.aPos + machine.na - 1) = some lastLeft ∧
      machine.state.data.read?
          (machine.bPos + Int.ofNat (machine.nb - 1)) = some lastRight ∧
      lt lastRight.key.value lastLeft.key.value = true

/-! ## Terminal extraction -/

/-- Exact semantic output carried by either successful terminal helper. -/
structure MergeLoSemanticOutput
    (lt : BoolComparator alpha)
    (call : MergeAtCall (Occurrence alpha) nu)
    (state : MergeState (Occurrence alpha) nu) : Prop where
  exactRange :
    (sortSliceRangeEntries state.data call.ssa.toNat
      (call.na + call.nb)).toList = mergeLoTargetEntries lt call
  frame : EqualOutsideRange call.state.data state.data
    call.ssa.toNat (call.na + call.nb)

end CPythonListsort
