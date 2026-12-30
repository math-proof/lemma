module
public import Def.CPythonListsort.Code.Assembly.BinarysortSafety
public import Lemma.List.Atlas.CPythonListsort.Code.Assembly.AccessTrace
public import Lemma.List.Atlas.CPythonListsort.Code.Assembly.SortSliceSafety
public section
open CPythonListsort AccessTrace
attribute [local simp] TraceResult.erase_pure TraceResult.erase_markFuelExhausted TraceResult.erase_failure

namespace CPythonListsort

/--
[erase_binarysortSearchTraced](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/BinarysortSafety.lean)
-/
lemma erase_binarysortSearchTraced
  {κ : Type u}
  {ν : Type v}
  {fuel : Nat}
  {lt : BoolComparator κ}
  {slice : SortSlice κ ν}
  {base : Int}
  {pivot : SortSliceEntry κ ν}
  {left right : Nat} :
-- imply
  (binarysortSearchTraced? fuel lt slice base pivot left right).erase = binarysortSearch? fuel lt slice base pivot left right := by
-- proof
  induction fuel generalizing left right with
  | zero =>
    by_cases hactive : left < right <;>
      simp [binarysortSearchTraced?, binarysortSearch?, hactive]
  | succ fuel ih =>
    by_cases hactive : left < right
    · let middle := (left + right) / 2
      simp only [binarysortSearchTraced?, binarysortSearch?, hactive, ite_true,
        TraceResult.erase_bind, TraceResult.erase_sortSliceKeysRead]
      cases hread : slice.read? (base + Int.ofNat middle) with
      | none => simp [binarysortBindOptionAcross]
      | some entry =>
        by_cases hlt : lt pivot.key entry.key = true <;>
          simp [binarysortBindOptionAcross, iflt, hlt, ih]
    · simp [binarysortSearchTraced?, binarysortSearch?, hactive]

end CPythonListsort

namespace CPythonListsort

variable {κ : Type u} {ν : Type v}
/--
[memmove_backward_eq](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/BinarysortSafety.lean)
-/
private lemma memmove_backward_eq (slice : SortSlice κ ν) (base : Int)
  (position count : Nat) :
  slice.memmove? (base + Int.ofNat (position + 1))
    (base + Int.ofNat position) count =
    SortSlice.memmoveBackward? count slice
      (base + Int.ofNat (position + 1)) (base + Int.ofNat position) := by
  simp [SortSlice.memmove?, SortSlice.memmoveDirection]

end CPythonListsort

namespace CPythonListsort

/--
[erase_binarysortShiftInsertTraced_of_pivot](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/BinarysortSafety.lean)
-/
lemma erase_binarysortShiftInsertTraced_of_pivot
  {κ : Type u}
  {ν : Type v}
  {valuesPresent : Bool}
  {slice : SortSlice κ ν}
  {base : Int}
  {ok position : Nat}
  {pivot : SortSliceEntry κ ν}
-- given
  (hpivot : slice.read? (base + Int.ofNat ok) = some pivot) :
-- imply
  (binarysortShiftInsertTraced? valuesPresent slice base ok position pivot).erase = (do let shifted ← slice.memmove? (base + Int.ofNat (position + 1)) (base + Int.ofNat position) (ok - position); shifted.write? (base + Int.ofNat position) pivot) := by
-- proof
  unfold binarysortShiftInsertTraced?
  simp only [TraceResult.erase_bind,
    SortSlice.erase_memmoveBackwardKeysTraced,
    TraceResult.erase_sortSliceKeysWrite]
  rw [memmove_backward_eq]
  cases hshift : SortSlice.memmoveBackward? (ok - position) slice
    (base + Int.ofNat (position + 1)) (base + Int.ofNat position) with
  | none => simp
  | some shifted =>
    have hshift' :
      SortSlice.memmoveBackward? (ok - position) slice
        (base + (position : Int) + 1) (base + (position : Int)) =
        some shifted := by
      simpa [Int.ofNat_eq_natCast, add_assoc] using hshift
    have hshift'' :
      SortSlice.memmoveBackward? (ok - position) slice
        (base + ((position : Int) + 1)) (base + (position : Int)) =
        some shifted := by
      simpa [add_assoc] using hshift'
    cases hwrite : shifted.write? (base + Int.ofNat position) pivot with
    | none =>
      have hwrite' : shifted.write? (base + (position : Int)) pivot = none := by
        simpa [Int.ofNat_eq_natCast] using hwrite
      simp [hwrite']
    | some inserted =>
      have hwrite' :
        shifted.write? (base + (position : Int)) pivot = some inserted := by
        simpa [Int.ofNat_eq_natCast] using hwrite
      cases valuesPresent
      · simp [hwrite']
      · have hpivot' :
          slice.read? (base + (ok : Int)) = some pivot := by
          simpa [Int.ofNat_eq_natCast] using hpivot
        simp [TraceResult.erase_bind, TraceResult.erase_sortSliceValuesRead, SortSlice.erase_memmoveBackwardValuesTraced, TraceResult.erase_sortSliceValuesWrite, hpivot', hshift'', hwrite']

end CPythonListsort

namespace CPythonListsort

/--
[erase_binarysortLoopTraced](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/BinarysortSafety.lean)
-/
lemma erase_binarysortLoopTraced
  {κ : Type u}
  {ν : Type v}
  {fuel : Nat}
  {state : MergeState κ ν}
  {slice : SortSlice κ ν}
  {base : Int}
  {n ok : Nat} :
-- imply
  (binarysortLoopTraced? fuel state slice base n ok).erase = binarysortLoop? fuel state slice base n ok := by
-- proof
  induction fuel generalizing slice ok with
  | zero =>
    by_cases hactive : ok < n <;>
      simp [binarysortLoopTraced?, binarysortLoop?, hactive]
  | succ fuel ih =>
    by_cases hactive : ok < n
    · rw [binarysortLoopTraced?, binarysortLoop?, ite_eq_left hactive,
      ite_eq_left hactive]
      simp only [TraceResult.erase_bind,
        TraceResult.erase_sortSliceKeysRead]
      cases hpivot : slice.read? (base + Int.ofNat ok) with
      | none => simp [binarysortBindOptionAcross]
      | some pivot =>
        simp only [Option.bind_some, binarysortBindOptionAcross]
        rw [erase_binarysortSearchTraced]
        cases hsearch : binarysortSearch? (ok + 1) state.key_compare slice
          base pivot 0 ok with
        | none => simp
        | some search =>
          simp only [Option.bind_some]
          cases hexhausted : search.fuelExhausted
          · simp only [Bool.false_eq_true, ite_false,
            TraceResult.erase_bind]
            rw [erase_binarysortShiftInsertTraced_of_pivot
              hpivot]
            simp [ih, Option.bind_assoc]
          · simp
    · simp [binarysortLoopTraced?, binarysortLoop?, hactive]

end CPythonListsort

namespace CPythonListsort

/--
[erase_binarysortTraced](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/BinarysortSafety.lean)
-/
lemma erase_binarysortTraced
  {κ : Type u}
  {ν : Type v}
  {state : MergeState κ ν}
  {slice : SortSlice κ ν}
  {base : Int}
  {n ok : Nat} :
-- imply
  (binarysortTraced? state slice base n ok).erase = binarysort? state slice base n ok := by
-- proof
  unfold binarysortTraced? binarysort?
  by_cases hadmitted : 1 ≤ n ∧ ok ≤ n ∧ n ≤ MAX_MINRUN.toNat
  · simp [hadmitted, erase_binarysortLoopTraced]
  · simp [hadmitted]

end CPythonListsort

