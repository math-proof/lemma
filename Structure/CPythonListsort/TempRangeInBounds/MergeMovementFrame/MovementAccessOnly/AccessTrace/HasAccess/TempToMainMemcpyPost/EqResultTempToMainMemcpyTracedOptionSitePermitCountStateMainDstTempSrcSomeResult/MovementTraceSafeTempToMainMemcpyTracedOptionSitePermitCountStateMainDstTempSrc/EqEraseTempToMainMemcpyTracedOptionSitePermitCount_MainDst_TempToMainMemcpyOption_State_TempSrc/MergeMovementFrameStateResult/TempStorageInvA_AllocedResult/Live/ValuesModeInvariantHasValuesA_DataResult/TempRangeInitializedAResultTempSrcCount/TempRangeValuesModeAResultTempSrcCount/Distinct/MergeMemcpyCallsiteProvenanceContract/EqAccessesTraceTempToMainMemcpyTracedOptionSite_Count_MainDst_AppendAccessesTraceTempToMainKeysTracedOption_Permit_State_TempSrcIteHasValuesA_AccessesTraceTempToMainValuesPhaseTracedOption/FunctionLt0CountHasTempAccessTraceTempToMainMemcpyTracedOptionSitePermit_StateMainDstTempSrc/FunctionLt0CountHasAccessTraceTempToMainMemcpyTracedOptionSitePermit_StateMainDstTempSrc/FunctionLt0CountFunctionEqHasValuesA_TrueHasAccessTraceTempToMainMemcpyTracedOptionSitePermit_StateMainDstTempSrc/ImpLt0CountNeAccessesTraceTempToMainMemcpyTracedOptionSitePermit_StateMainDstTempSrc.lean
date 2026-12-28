/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/MergeTracePrimitives.lean -/

module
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
@[expose] public section


namespace CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess

universe u v
open SortSlice
structure TempToMainMemcpyPost
    (site : MergeMemcpySite) (permit : site.TempToMainPermit) (count : Nat)
    (state result : MergeState κ ν) (mainDst tempSrc : Int) : Prop where
  success :
    (tempToMainMemcpyTraced? site permit count state mainDst tempSrc).result =
      some result
  traceSafe :
    MovementTraceSafe
      (tempToMainMemcpyTraced? site permit count state mainDst tempSrc)
  exactErasure :
    (tempToMainMemcpyTraced? site permit count state mainDst tempSrc).erase =
      tempToMainMemcpy? count state mainDst tempSrc
  frame : MergeMovementFrame state result
  tempInvariant : TempStorageInv result.a result.alloced
  tempLive : result.a.Live
  valuesMode : SortSlice.ValuesModeInvariant result.a.hasValues result.data
  initialized : TempRangeInitialized result.a tempSrc count
  tempValuesMode : TempRangeValuesMode result.a tempSrc count
  provenance : site.backings.Distinct
  /-- The complete generic `sortslice_memcpy` safety boundary used by this
  classified call site: distinct backing is admissible, while an overlapping
  same-backing request is rejected with an empty trace. -/
  provenanceContract : MergeMemcpyCallsiteProvenanceContract κ ν
  phaseOrder :
    (tempToMainMemcpyTraced? site permit count state mainDst tempSrc).trace.accesses =
      (tempToMainKeysTraced? site permit count state mainDst tempSrc).trace.accesses ++
        (if state.a.hasValues then
          (tempToMainValuesPhaseTraced? site permit count state mainDst
            tempSrc).trace.accesses
        else [])
  tempReadEvent : 0 < count →
    (tempToMainMemcpyTraced? site permit count state mainDst
      tempSrc).trace.HasTempAccess .read
  inputKeyEvent : 0 < count →
    (tempToMainMemcpyTraced? site permit count state mainDst
      tempSrc).trace.HasAccess .write .inputKeys
  synchronizedValuesEvent : 0 < count → state.a.hasValues = true →
    (tempToMainMemcpyTraced? site permit count state mainDst
      tempSrc).trace.HasAccess .write .synchronizedValues
  nonempty : 0 < count →
    (tempToMainMemcpyTraced? site permit count state mainDst
      tempSrc).trace.accesses ≠ []

end CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess
