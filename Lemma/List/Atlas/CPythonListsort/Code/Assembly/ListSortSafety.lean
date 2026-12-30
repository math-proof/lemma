module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.CPythonListsort.Code.Assembly.ListSortTermination
public import Lemma.List.Atlas.CPythonListsort.Code.Assembly.ListSortLocalBounds
open CPythonListsort
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[listsort_safe](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/ListSortSafety.lean)
-/
@[path]
private lemma main
  {κ : Type u}
  {ν : Type v}
  {lt : BoolComparator κ}
  {reverse : Bool}
  {input : ListSortInput κ ν}
-- given
  (hSize : input.slice.entries.size ≤ PY_LIST_MAX) :
-- imply
  let execution := listSortTraced? lt reverse input; (∃ result, execution.result = some result) ∧ execution.trace.fuelExhausted = false ∧ execution.trace.stackDepthMax ≤ 61 ∧ 61 < MAX_MERGE_PENDING ∧ execution.trace.allAccessesInBounds := by
-- proof
  obtain ⟨result, hSafe⟩ := listSortTraced_safe lt reverse input hSize
  exact ⟨⟨result, hSafe.resultEq⟩, hSafe.traceSafety.fuel,
    hSafe.traceSafety.stackDepth,
    by norm_num [MAX_MERGE_PENDING],
    listSortTraced_allAccessesInBounds lt reverse input hSize⟩


/--
[listsort_safe](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/ListSortSafety.lean)
-/
public abbrev CPythonListsort.listsort_safe := @_root_.main


/--
[listsort_safe_keyed](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/ListSortSafety.lean)
-/
@[path]
private lemma listsort_safe_keyed_path
  {κ : Type u}
  {ν : Type v}
  {lt : κ → κ → Bool}
  {reverse : Bool}
  {entries : Array (κ × ν)}
-- given
  (hSize : entries.size ≤ PY_LIST_MAX) :
-- imply
  let execution := listSortTraced? lt reverse (ListSortInput.keyed entries); (∃ result, execution.result = some result) ∧ execution.trace.fuelExhausted = false ∧ execution.trace.stackDepthMax ≤ 61 ∧ 61 < MAX_MERGE_PENDING ∧ execution.trace.allAccessesInBounds := by
-- proof
  apply main lt reverse (ListSortInput.keyed entries)
  simpa [ListSortInput.keyed] using hSize


/--
[listsort_safe_keyed](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/ListSortSafety.lean)
-/
public abbrev CPythonListsort.listsort_safe_keyed := @_root_.listsort_safe_keyed_path


/--
[listsort_safe_unkeyed](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/ListSortSafety.lean)
-/
@[path]
private lemma listsort_safe_unkeyed_path
  {κ : Type u}
  {ν : Type v}
  {lt : α → α → Bool}
  {reverse : Bool}
  {xs : Array α}
-- given
  (hSize : xs.size ≤ PY_LIST_MAX) :
-- imply
  let execution := listSortTraced? lt reverse (ListSortInput.unkeyed xs); (∃ result, execution.result = some result) ∧ execution.trace.fuelExhausted = false ∧ execution.trace.stackDepthMax ≤ 61 ∧ 61 < MAX_MERGE_PENDING ∧ execution.trace.allAccessesInBounds := by
-- proof
  simpa using
    main (κ := α) (ν := PUnit) lt reverse (ListSortInput.unkeyed xs)
      (by simpa [ListSortInput.unkeyed, ListSortInput.unkeyedAs] using hSize)


-- created on 2026-10-23
-- updated on 2026-12-30