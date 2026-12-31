import Mathlib
import Initialize.Tactic.Attr.Basic
import Structure.CPythonListsort.Code.Assembly.ListSortTermination


open CPythonListsort

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/--
[listSortImplTraced_tempPayloadAccessesLive](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/TempStorageLiveness.lean)
-/
@[path]
private lemma listSortImplTraced_tempPayloadAccessesLive
  {κ : Type u}
  {ν : Type v}
  {lt : BoolComparator κ}
  {input : SortSlice κ ν}
-- given
  (reverse hasKeyfunc : Bool)
  (hSize : input.entries.size ≤ PY_LIST_MAX)
  (hMode : SortSlice.ValuesModeInvariant hasKeyfunc input) :
-- imply
  (listSortImplTraced? lt reverse hasKeyfunc input).trace.tempPayloadAccessesLive := by
-- proof
  sorry


/--
[listSortTraced_tempPayloadAccessesLive](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/TempStorageLiveness.lean)
-/
@[path]
private lemma listSortTraced_tempPayloadAccessesLive
  {κ : Type u}
  {ν : Type v}
  {lt : BoolComparator κ}
  {reverse : Bool}
  {input : ListSortInput κ ν}
-- given
  (hSize : input.slice.entries.size ≤ PY_LIST_MAX) :
-- imply
  (listSortTraced? lt reverse input).trace.tempPayloadAccessesLive := by
-- proof
  sorry


-- created on 2026-10-23
