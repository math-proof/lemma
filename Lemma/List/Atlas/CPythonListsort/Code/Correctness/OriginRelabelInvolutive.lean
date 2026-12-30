module
public import Mathlib
public import Def.CPythonListsort.Code.Correctness.OriginRelabelEquivariance

public section
open CPythonListsort

namespace CPythonListsort

/--
[mirrorOrigin_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/OriginRelabelEquivariance.lean)
-/
@[simp]
lemma mirrorOrigin_involutive
  {size origin : Nat} :
-- imply
  mirrorOrigin size (mirrorOrigin size origin) = origin := by
-- proof
  by_cases h : origin < size
  · have hmirror : size - 1 - origin < size := by omega
    simp [mirrorOrigin, h, hmirror]
    omega
  · simp [mirrorOrigin, h]

end CPythonListsort


namespace CPythonListsort

/--
[mirrorOccurrence_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/OriginRelabelEquivariance.lean)
-/
@[simp]
lemma mirrorOccurrence_involutive
  {alpha : Type u}
  {size : Nat}
  {entry : Occurrence alpha} :
-- imply
  mirrorOccurrence size (mirrorOccurrence size entry) = entry := by
-- proof
  cases entry
  simp [mirrorOccurrence]

end CPythonListsort


namespace CPythonListsort

/--
[mirrorSortSliceEntry_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/OriginRelabelEquivariance.lean)
-/
@[simp]
lemma mirrorSortSliceEntry_involutive
  {alpha : Type u}
  {nu : Type v}
  {size : Nat}
  {entry : SortSliceEntry (Occurrence alpha) nu} :
-- imply
  mirrorSortSliceEntry size (mirrorSortSliceEntry size entry) = entry := by
-- proof
  cases entry
  simp [mirrorSortSliceEntry]

end CPythonListsort


namespace CPythonListsort

/--
[mirrorSortSlice_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/OriginRelabelEquivariance.lean)
-/
@[simp]
lemma mirrorSortSlice_involutive
  {alpha : Type u}
  {nu : Type v}
  {size : Nat}
  {slice : SortSlice (Occurrence alpha) nu} :
-- imply
  mirrorSortSlice size (mirrorSortSlice size slice) = slice := by
-- proof
  cases slice with
  | mk entries =>
    simp only [mirrorSortSlice, Array.map_map]
    simp [Function.comp_def]

end CPythonListsort


namespace CPythonListsort

/--
[mirrorTempStorage_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/OriginRelabelEquivariance.lean)
-/
@[simp]
lemma mirrorTempStorage_involutive
  {alpha : Type u}
  {nu : Type v}
  {size : Nat}
  {storage : TempStorage (Occurrence alpha) nu} :
-- imply
  mirrorTempStorage size (mirrorTempStorage size storage) = storage := by
-- proof
  cases storage with
  | mk cells backing hasValues =>
    simp [mirrorTempStorage, Array.map_map, Function.comp_def]

end CPythonListsort


namespace CPythonListsort

/--
[mirrorMergeState_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/OriginRelabelEquivariance.lean)
-/
@[simp]
lemma mirrorMergeState_involutive
  {alpha : Type u}
  {nu : Type v}
  {size : Nat}
  {state : MergeState (Occurrence alpha) nu} :
-- imply
  mirrorMergeState size (mirrorMergeState size state) = state := by
-- proof
  cases state
  simp [mirrorMergeState]

end CPythonListsort
