/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/ReverseSliceSafety.lean -/

module
public import Def.CPythonListsort.Code.Transcription.ReverseSlice
public import Inductive.CPythonListsort.Code.Assembly.ReverseSliceSafety
public import Def.CPythonListsort.Code.Assembly.ReverseSliceSafety
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part6
@[expose] public section


namespace CPythonListsort.ReverseSlicePhase

universe u v
variable {κ : Type u} {ν : Type v}
/-- Safety result for one physical half-open reversal. -/
structure ReverseSlicePhaseSafetyPost
    (phase : ReverseSlicePhase) (before : SortSlice κ ν) (lo hi : Int)
    (valuesPresent : Bool) (result : ReverseSliceResult κ ν) : Prop where
  resultEq :
    (reverseSlicePhaseTraced? phase before lo hi).result = some result
  resultFuel : result.fuelExhausted = false
  traceFuel :
    (reverseSlicePhaseTraced? phase before lo hi).trace.fuelExhausted = false
  accessesInBounds :
    (reverseSlicePhaseTraced? phase before lo hi).trace.allAccessesInBounds
  tempAccessesLive :
    (reverseSlicePhaseTraced? phase before lo hi).trace.tempPayloadAccessesLive
  noPushes :
    (reverseSlicePhaseTraced? phase before lo hi).trace.pushDepths = []
  exactErasure :
    (reverseSlicePhaseTraced? phase before lo hi).erase =
      reverseSlice? before lo hi
  valuesMode : SortSlice.ValuesModeInvariant valuesPresent result.slice
  sizeEq : result.slice.entries.size = before.entries.size

end CPythonListsort.ReverseSlicePhase
