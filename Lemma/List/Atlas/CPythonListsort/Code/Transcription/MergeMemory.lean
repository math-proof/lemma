module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.CPythonListsort.Code.Transcription.MergeMemory.Part3
public import Lemma.List.Atlas.CPythonListsort.Code.Transcription.SortSlice
open CPythonListsort List


/--
[mergeDataMemmove_eq](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeMemory.lean)
-/
@[path]
private lemma main
-- given
  (site : MergeMemmoveCallsite)
  (data : SortSlice κ ν)
  (dst src : Int)
  (count : Nat) :
-- imply
  mergeDataMemmove? site data dst src count = data.memmove? dst src count :=
-- proof
  rfl

/--
[mergeDataMemmove_entries_size_of_eq_some](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeMemory.lean)
-/
@[path]
private lemma mergeDataMemmove_entries_size_of_eq_some
  {site : MergeMemmoveCallsite}
  {data updated : SortSlice κ ν}
  {dst src : Int}
  {count : Nat}
-- given
  (h : mergeDataMemmove? site data dst src count = some updated) :
-- imply
  updated.entries.size = data.entries.size :=
-- proof
  List.Atlas.CPythonListsort.Code.Transcription.SortSlice.memmove_entries_size_of_eq_some data updated dst src count h

/--
[mergeFreemem_inline](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeMemory.lean)
-/
@[path]
private lemma mergeFreemem_inline
  {state : MergeState κ ν}
-- given
  (h : state.a.backing = .inline) :
-- imply
  mergeFreemem state = state := by
-- proof
  simp [mergeFreemem, h]

/--
[mergeFreemem_noninline](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeMemory.lean)
-/
@[path]
private lemma mergeFreemem_noninline
  {state : MergeState κ ν}
-- given
  (h : state.a.backing ≠ .inline) :
-- imply
  (mergeFreemem state).a = { state.a with cells := #[], backing := .released } := by
-- proof
  simp [mergeFreemem, h]

/--
[mergeFreemem_tempStorageInv](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeMemory.lean)
-/
@[path]
private lemma mergeFreemem_tempStorageInv
  {state : MergeState κ ν}
-- given
  (hInv : TempStorageInv state.a state.alloced) :
-- imply
  TempStorageInv (mergeFreemem state).a (mergeFreemem state).alloced := by
-- proof
  unfold mergeFreemem
  split
  · simpa using hInv
  · simp [TempStorageInv]

/--
[mergeGetmem_reused](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeMemory.lean)
-/
@[path]
private lemma mergeGetmem_reused
  {state : MergeState κ ν}
  {need : PySSize}
-- given
  (hReuse : need.sle state.alloced = true) :
-- imply
  mergeGetmem state need = { state := state, outcome := .reused } := by
-- proof
  simp [mergeGetmem, hReuse]

/--
[mergeGetmem_guardRejected](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeMemory.lean)
-/
@[path]
private lemma mergeGetmem_guardRejected
  {state : MergeState κ ν}
  {need : PySSize}
-- given
  (hReuse : need.sle state.alloced = false)
  (hGuard : mergeGetmemAllocationLimit state.a < need.toNat) :
-- imply
  mergeGetmem state need = { state := mergeFreemem state, outcome := .guardRejected } := by
-- proof
  simp [mergeGetmem, hReuse, hGuard]

/--
[mergeGetmem_grown](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeMemory.lean)
-/
@[path]
private lemma mergeGetmem_grown
  {state : MergeState κ ν}
  {need : PySSize}
-- given
  (hReuse : need.sle state.alloced = false)
  (hGuard : need.toNat ≤ mergeGetmemAllocationLimit state.a) :
-- imply
  let result := mergeGetmem state need
  result.outcome = .grown ∧ result.state.alloced = need ∧ result.state.a.backing = .heap ∧
    result.state.a.hasValues = state.a.hasValues ∧
    result.state.a.cells = Array.replicate need.toNat none := by
-- proof
  by_cases hInline : state.a.backing = .inline <;>
    simp [mergeGetmem, hReuse, Nat.not_lt.mpr hGuard, mergeFreemem, hInline]

/--
[mergeGetmem_grown_physicalSlots](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeMemory.lean)
-/
@[path]
private lemma mergeGetmem_grown_physicalSlots
  {state : MergeState κ ν}
  {need : PySSize}
-- given
  (hReuse : need.sle state.alloced = false)
  (hGuard : need.toNat ≤ mergeGetmemAllocationLimit state.a) :
-- imply
  (mergeGetmem state need).state.a.physicalSlots = state.a.multiplier * need.toNat := by
-- proof
  by_cases hInline : state.a.backing = .inline <;>
    by_cases hValues : state.a.hasValues = true <;>
      simp [mergeGetmem, hReuse, Nat.not_lt.mpr hGuard, mergeFreemem, hInline,
        TempStorage.physicalSlots, TempStorage.multiplier, hValues]

/--
[mergeGetmem_atAllocationLimit](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeMemory.lean)
-/
@[path]
private lemma mergeGetmem_atAllocationLimit
  {state : MergeState κ ν}
  {need : PySSize}
-- given
  (hReuse : need.sle state.alloced = false)
  (hLimit : need.toNat = mergeGetmemAllocationLimit state.a) :
-- imply
  (mergeGetmem state need).outcome = .grown :=
-- proof
  (mergeGetmem_grown (state := state) (need := need) hReuse (Nat.le_of_eq hLimit)).1

/--
[mergeGetmem_onePastAllocationLimit](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeMemory.lean)
-/
@[path]
private lemma mergeGetmem_onePastAllocationLimit
  {state : MergeState κ ν}
  {need : PySSize}
-- given
  (hReuse : need.sle state.alloced = false)
  (hLimit : need.toNat = mergeGetmemAllocationLimit state.a + 1) :
-- imply
  (mergeGetmem state need).outcome = .guardRejected := by
-- proof
  rw [mergeGetmem_guardRejected (state := state) (need := need) hReuse (by rw [hLimit]; omega)]

/--
[mergeGetmem_keyed_boundary_regression](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeMemory.lean)
-/
@[path]
private lemma mergeGetmem_keyed_boundary_regression
  {state : MergeState κ ν}
-- given
  (hValues : state.a.hasValues = true)
  (hGrowth : (((2 ^ 59 - 1 : Nat) : PySSize).sle state.alloced) = false) :
-- imply
  mergeGetmemAllocationLimit state.a = 2 ^ 59 - 1 ∧ (mergeGetmem state ((2 ^ 59 - 1 : Nat) : PySSize)).outcome = .grown ∧ (mergeGetmem state ((2 ^ 59 : Nat) : PySSize)).outcome = .guardRejected := by
-- proof
  have hRejectGrowth : (((2 ^ 59 : Nat) : PySSize).sle state.alloced) = false := by
    simp [BitVec.sle] at hGrowth ⊢
    omega
  have hLimit : mergeGetmemAllocationLimit state.a = 2 ^ 59 - 1 := by
    simp [mergeGetmemAllocationLimit, TempStorage.multiplier, hValues,
      PY_SSIZE_T_MAX, PY_OBJECT_PTR_BYTES]
  refine ⟨hLimit, ?_, ?_⟩
  ·
    apply mergeGetmem_atAllocationLimit (state := state) hGrowth
    simp [hLimit]
  ·
    apply mergeGetmem_onePastAllocationLimit (state := state) hRejectGrowth
    simp [hLimit]

public alias CPythonListsort.mergeDataMemmove_eq := main
public alias CPythonListsort.mergeDataMemmove_entries_size_of_eq_some := mergeDataMemmove_entries_size_of_eq_some
public alias CPythonListsort.mergeFreemem_inline := mergeFreemem_inline
public alias CPythonListsort.mergeFreemem_noninline := mergeFreemem_noninline
public alias CPythonListsort.mergeFreemem_tempStorageInv := mergeFreemem_tempStorageInv
public alias CPythonListsort.mergeGetmem_reused := mergeGetmem_reused
public alias CPythonListsort.mergeGetmem_guardRejected := mergeGetmem_guardRejected
public alias CPythonListsort.mergeGetmem_grown := mergeGetmem_grown
public alias CPythonListsort.mergeGetmem_grown_physicalSlots := mergeGetmem_grown_physicalSlots
public alias CPythonListsort.mergeGetmem_atAllocationLimit := mergeGetmem_atAllocationLimit
public alias CPythonListsort.mergeGetmem_onePastAllocationLimit := mergeGetmem_onePastAllocationLimit
public alias CPythonListsort.mergeGetmem_keyed_boundary_regression := mergeGetmem_keyed_boundary_regression


-- created on 2026-10-23
-- updated on 2026-12-10
