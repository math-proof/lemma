/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/ReverseSliceCorrectness.lean -/

module

public import Def.CPythonListsort.Code.Assembly.ReverseSliceSafety.Part2
public import Def.CPythonListsort.Code.Correctness.ReverseSliceCorrectness
public import Structure.CPythonListsort.ReverseSlicePhase.ReverseSliceSafetyPost.EqResultSortsliceReverseTracedOptionValuesPresentBeforeBase_SomeResult.EqFuelExhaustedResultFalse.EqFuelExhaustedTraceSortsliceReverseTracedOptionValuesPresentBeforeBase_False.AllAccessesInBoundsTraceSortsliceReverseTracedOptionValuesPresentBeforeBase.TempPayloadAccessesLiveTraceSortsliceReverseTracedOptionValuesPresentBeforeBase.EqPushDepthsTraceSortsliceReverseTracedOptionValuesPresentBeforeBase.EqEraseSortsliceReverseTracedOptionValuesPresent_Base_SortsliceReverseOptionBefore.ValuesModeInvariantValuesPresentSliceResult.EqSizeSEntries
/-!
# Exact correctness of slice reversal

This file connects the executable `reverse_slice` transcription to a reusable
mathematical operation on half-open array ranges.  The specification retains
the prefix and suffix verbatim and reverses exactly the selected middle.
-/
public section




namespace CPythonListsort

universe u v

variable {κ : Type u} {ν : Type v}

namespace ReverseRangeSpec

/-- Public exactness packet for the genuinely traced two-physical-phase
execution.  `safety` is the existing reviewed safety/erasure certificate;
the remaining fields identify its result with the mathematical reversal. -/
structure SortsliceReverseCorrectnessPost
    (before : SortSlice κ ν) (valuesPresent : Bool) (base : Int) (n : Nat)
    (result : ReverseSliceResult κ ν) : Prop where
  safety : ReverseSlicePhase.ReverseSliceSafetyPost before valuesPresent base n result
  entriesEq :
    result.slice.entries =
      ReverseRangeSpec.reverseRangeEntries before.entries base.toNat
        (base.toNat + n)
  prefixMiddleSuffix :
    result.slice.entries.toList =
      before.entries.toList.take base.toNat ++
        (before.entries.toList.drop base.toNat |>.take n).reverse ++
          before.entries.toList.drop (base.toNat + n)
  wholeEntries : result.slice.entries.toList.Perm before.entries.toList
  beforeFrame :
    ∀ k, k < base.toNat → result.slice.entries[k]? = before.entries[k]?
  afterFrame :
    ∀ k, base.toNat + n ≤ k →
      result.slice.entries[k]? = before.entries[k]?
  involutiveExecution :
    ∃ second,
      sortsliceReverse? result.slice base n = some second ∧
        second.fuelExhausted = false ∧
        second.slice = before

end ReverseRangeSpec
end CPythonListsort
