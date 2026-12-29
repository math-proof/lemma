module
import all Def.CPythonListsort.Code.Correctness.ReverseSliceCorrectness
import all Def.CPythonListsort.Code.Correctness.SortSliceRange

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.CPythonListsort.Code.Correctness.ReverseSliceCorrectness
public import Def.CPythonListsort.Code.Correctness.SortSliceRange

public section

open CPythonListsort


namespace CPythonListsort.ReverseRangeSpec

private lemma getElem?_reverseRange_before (xs : Array α) (start stop k : Nat)
  (hstart : start ≤ stop) (hstop : stop ≤ xs.size) (hk : k < start) :
  (reverseRangeEntries xs start stop)[k]? = xs[k]? := by
  have hstartSize : start ≤ xs.size := hstart.trans hstop
  have hprefixSize : (xs.extract 0 start).size = start := by
    simp
    omega
  have hmiddleSize : (xs.extract start stop).size = stop - start := by
    simp
    omega
  have hleftSize :
    (xs.extract 0 start ++ (xs.extract start stop).reverse).size = stop := by
    simp [hprefixSize, hmiddleSize]
    omega
  rw [reverseRangeEntries, Array.getElem?_append, hleftSize,
    ite_eq_left (hk.trans_le hstart), Array.getElem?_append, hprefixSize,
    ite_eq_left hk,
    Array.getElem?_extract]
  rw [ite_eq_left (by simpa [hstartSize] using hk)]
  simp

private lemma getElem?_reverseRange_after (xs : Array α) (start stop k : Nat)
  (hstart : start ≤ stop) (hstop : stop ≤ xs.size) (hk : stop ≤ k) :
  (reverseRangeEntries xs start stop)[k]? = xs[k]? := by
  have hstartSize : start ≤ xs.size := hstart.trans hstop
  have hprefixSize : (xs.extract 0 start).size = start := by
    simp
    omega
  have hmiddleSize : (xs.extract start stop).size = stop - start := by
    simp
    omega
  have hleftSize :
    (xs.extract 0 start ++ (xs.extract start stop).reverse).size = stop := by
    simp [hprefixSize, hmiddleSize]
    omega
  rw [reverseRangeEntries, Array.getElem?_append, hleftSize,
    ite_eq_right (not_lt_of_ge hk), Array.getElem?_extract]
  simp only [min_self]
  have hkIndex : stop + (k - stop) = k := Nat.add_sub_of_le hk
  by_cases hkSize : k < xs.size
  · have hoff : k - stop < xs.size - stop := by omega
    rw [ite_eq_left hoff, hkIndex]
  · have hoff : ¬k - stop < xs.size - stop := by omega
    rw [ite_eq_right hoff, Array.getElem?_eq_none (Nat.le_of_not_gt hkSize)]

/--
[sortSliceRangeEntries_reverseRange_self](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/ReverseRangeSupport.lean)
-/
lemma sortSliceRangeEntries_reverseRange_self
  {slice : SortSlice κ ν}
  {start count : Nat}
-- given
  (hstop : start + count ≤ slice.entries.size) :
-- imply
  sortSliceRangeEntries ({ entries := reverseRangeEntries slice.entries start (start + count) } : SortSlice κ ν) start count = (sortSliceRangeEntries slice start count).reverse := by
-- proof
  apply Array.toList_inj.mp
  have hstart : start ≤ slice.entries.size := by omega
  simp [sortSliceRangeEntries, reverseRangeEntries, List.extract_eq_take_drop,
    min_eq_left hstart, min_eq_left hstop]

end CPythonListsort.ReverseRangeSpec

namespace CPythonListsort.ReverseRangeSpec

/--
[sortSliceRangeKeys_reverseRange_self](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/ReverseRangeSupport.lean)
-/
lemma sortSliceRangeKeys_reverseRange_self
  {slice : SortSlice κ ν}
  {start count : Nat}
-- given
  (hstop : start + count ≤ slice.entries.size) :
-- imply
  sortSliceRangeKeys ({ entries := reverseRangeEntries slice.entries start (start + count) } : SortSlice κ ν) start count = (sortSliceRangeKeys slice start count).reverse := by
-- proof
  simp only [sortSliceRangeKeys]
  rw [sortSliceRangeEntries_reverseRange_self hstop]
  simp

end CPythonListsort.ReverseRangeSpec

namespace CPythonListsort.ReverseRangeSpec

/--
[equalOutsideRange_reverseRange](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/ReverseRangeSupport.lean)
-/
lemma equalOutsideRange_reverseRange
  {slice : SortSlice κ ν}
  {start count : Nat}
-- given
  (hstop : start + count ≤ slice.entries.size) :
-- imply
  EqualOutsideRange slice ({ entries := reverseRangeEntries slice.entries start (start + count) } : SortSlice κ ν) start count := by
-- proof
  have hsize : (reverseRangeEntries slice.entries start (start + count)).size = slice.entries.size := by
    simp [reverseRangeEntries]
    omega
  refine ⟨hsize.symm, ?_⟩
  intro otherStart otherCount hdisjoint
  apply Array.ext_getElem?
  intro offset
  simp only [sortSliceRangeEntries, Array.getElem?_extract, hsize]
  by_cases hoff :
    offset < min (otherStart + otherCount) slice.entries.size - otherStart
  · rw [ite_eq_left hoff, ite_eq_left hoff]
    obtain hbefore | hafter := hdisjoint
    · rw [getElem?_reverseRange_before slice.entries start (start + count)
      (otherStart + offset) (by omega) hstop (by omega)]
    · rw [getElem?_reverseRange_after slice.entries start (start + count)
      (otherStart + offset) (by omega) hstop (by omega)]
  · rw [ite_eq_right hoff, ite_eq_right hoff]

end CPythonListsort.ReverseRangeSpec


-- created on 2026-10-23
end
