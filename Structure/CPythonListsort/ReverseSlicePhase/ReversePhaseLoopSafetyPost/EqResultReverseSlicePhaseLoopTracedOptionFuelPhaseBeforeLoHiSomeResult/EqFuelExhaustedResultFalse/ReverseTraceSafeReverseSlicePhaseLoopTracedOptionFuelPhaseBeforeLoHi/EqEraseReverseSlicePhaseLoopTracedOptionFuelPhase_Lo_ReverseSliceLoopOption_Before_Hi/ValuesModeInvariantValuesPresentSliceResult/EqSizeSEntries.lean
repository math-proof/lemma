/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/ReverseSliceSafety.lean -/

module
public import Structure.CPythonListsort.Code.Assembly.ReverseSliceSafety
@[expose] public section


namespace CPythonListsort.ReverseSlicePhase

universe u v
variable {κ : Type u} {ν : Type v}
structure ReversePhaseLoopSafetyPost
    (fuel : Nat) (phase : ReverseSlicePhase) (before : SortSlice κ ν)
    (lo hi : Int) (valuesPresent : Bool)
    (result : ReverseSliceResult κ ν) : Prop where
  resultEq :
    (reverseSlicePhaseLoopTraced? fuel phase before lo hi).result = some result
  resultFuel : result.fuelExhausted = false
  traceSafe : ReverseTraceSafe
    (reverseSlicePhaseLoopTraced? fuel phase before lo hi)
  exactErasure :
    (reverseSlicePhaseLoopTraced? fuel phase before lo hi).erase =
      reverseSliceLoop? fuel before lo hi
  valuesMode : SortSlice.ValuesModeInvariant valuesPresent result.slice
  sizeEq : result.slice.entries.size = before.entries.size

end CPythonListsort.ReverseSlicePhase
