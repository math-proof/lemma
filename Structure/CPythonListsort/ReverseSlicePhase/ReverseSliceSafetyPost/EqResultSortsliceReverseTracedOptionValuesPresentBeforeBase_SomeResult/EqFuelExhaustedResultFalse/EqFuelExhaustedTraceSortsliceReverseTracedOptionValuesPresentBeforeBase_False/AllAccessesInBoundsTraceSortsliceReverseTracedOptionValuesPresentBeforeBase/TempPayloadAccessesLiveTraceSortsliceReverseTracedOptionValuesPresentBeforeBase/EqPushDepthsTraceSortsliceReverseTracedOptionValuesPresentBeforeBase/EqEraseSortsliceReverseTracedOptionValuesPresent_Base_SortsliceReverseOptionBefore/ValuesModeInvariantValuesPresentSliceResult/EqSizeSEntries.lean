/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/ReverseSliceSafety.lean -/

module
public import Def.CPythonListsort.Code.Assembly.ReverseSliceSafety
public import Def.CPythonListsort.Code.Assembly.AccessTrace.Part6
@[expose] public section


namespace CPythonListsort.ReverseSlicePhase

universe u v
variable {κ : Type u} {ν : Type v}
/-- Public safety certificate for the complete synchronized reversal. -/
structure ReverseSliceSafetyPost
    (before : SortSlice κ ν) (valuesPresent : Bool) (base : Int) (n : Nat)
    (result : ReverseSliceResult κ ν) : Prop where
  resultEq :
    (sortsliceReverseTraced? valuesPresent before base n).result = some result
  resultFuel : result.fuelExhausted = false
  traceFuel :
    (sortsliceReverseTraced? valuesPresent before base n).trace.fuelExhausted =
      false
  accessesInBounds :
    (sortsliceReverseTraced? valuesPresent before base n).trace.allAccessesInBounds
  tempAccessesLive :
    (sortsliceReverseTraced? valuesPresent before base n).trace.tempPayloadAccessesLive
  noPushes :
    (sortsliceReverseTraced? valuesPresent before base n).trace.pushDepths = []
  exactErasure :
    (sortsliceReverseTraced? valuesPresent before base n).erase =
      sortsliceReverse? before base n
  valuesMode : SortSlice.ValuesModeInvariant valuesPresent result.slice
  sizeEq : result.slice.entries.size = before.entries.size

end CPythonListsort.ReverseSlicePhase
