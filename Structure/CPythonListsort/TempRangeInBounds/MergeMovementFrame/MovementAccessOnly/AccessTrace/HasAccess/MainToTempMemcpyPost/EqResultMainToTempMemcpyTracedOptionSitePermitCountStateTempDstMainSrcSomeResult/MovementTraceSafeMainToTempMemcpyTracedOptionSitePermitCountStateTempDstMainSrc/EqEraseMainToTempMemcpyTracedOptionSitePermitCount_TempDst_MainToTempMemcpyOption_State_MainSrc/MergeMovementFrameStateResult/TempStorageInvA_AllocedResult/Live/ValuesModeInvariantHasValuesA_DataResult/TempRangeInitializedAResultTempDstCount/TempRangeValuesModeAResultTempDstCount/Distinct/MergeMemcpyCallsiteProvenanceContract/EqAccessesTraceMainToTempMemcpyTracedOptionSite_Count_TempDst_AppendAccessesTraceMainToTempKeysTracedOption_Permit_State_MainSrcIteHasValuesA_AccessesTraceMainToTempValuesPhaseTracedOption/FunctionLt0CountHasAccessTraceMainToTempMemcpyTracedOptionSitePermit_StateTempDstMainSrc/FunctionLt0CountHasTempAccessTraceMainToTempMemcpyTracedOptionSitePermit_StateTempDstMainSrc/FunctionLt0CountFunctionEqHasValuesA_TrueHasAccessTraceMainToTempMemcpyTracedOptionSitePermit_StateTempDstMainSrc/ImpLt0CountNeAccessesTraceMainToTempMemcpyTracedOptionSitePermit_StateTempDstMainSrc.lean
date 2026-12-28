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
@[expose] public section


namespace CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess

universe u v
open SortSlice
structure MainToTempMemcpyPost
    (site : MergeMemcpySite) (permit : site.MainToTempPermit) (count : Nat)
    (state result : MergeState κ ν) (tempDst mainSrc : Int) : Prop where
  success :
    (mainToTempMemcpyTraced? site permit count state tempDst mainSrc).result =
      some result
  traceSafe :
    MovementTraceSafe
      (mainToTempMemcpyTraced? site permit count state tempDst mainSrc)
  exactErasure :
    (mainToTempMemcpyTraced? site permit count state tempDst mainSrc).erase =
      mainToTempMemcpy? count state tempDst mainSrc
  frame : MergeMovementFrame state result
  tempInvariant : TempStorageInv result.a result.alloced
  tempLive : result.a.Live
  valuesMode : SortSlice.ValuesModeInvariant result.a.hasValues result.data
  initialized : TempRangeInitialized result.a tempDst count
  tempValuesMode : TempRangeValuesMode result.a tempDst count
  provenance : site.backings.Distinct
  /-- The complete generic `sortslice_memcpy` safety boundary used by this
  classified call site: distinct backing is admissible, while an overlapping
  same-backing request is rejected with an empty trace. -/
  provenanceContract : MergeMemcpyCallsiteProvenanceContract κ ν
  phaseOrder :
    (mainToTempMemcpyTraced? site permit count state tempDst mainSrc).trace.accesses =
      (mainToTempKeysTraced? site permit count state tempDst mainSrc).trace.accesses ++
        (if state.a.hasValues then
          (mainToTempValuesPhaseTraced? site permit count state tempDst
            mainSrc).trace.accesses
        else [])
  inputKeyEvent : 0 < count →
    (mainToTempMemcpyTraced? site permit count state tempDst
      mainSrc).trace.HasAccess .read .inputKeys
  tempWriteEvent : 0 < count →
    (mainToTempMemcpyTraced? site permit count state tempDst
      mainSrc).trace.HasTempAccess .write
  synchronizedValuesEvent : 0 < count → state.a.hasValues = true →
    (mainToTempMemcpyTraced? site permit count state tempDst
      mainSrc).trace.HasAccess .read .synchronizedValues
  nonempty : 0 < count →
    (mainToTempMemcpyTraced? site permit count state tempDst
      mainSrc).trace.accesses ≠ []

end CPythonListsort.TempRangeInBounds.MergeMovementFrame.MovementAccessOnly.AccessTrace.HasAccess
