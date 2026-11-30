module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Structure.CPythonListsort.Code.Correctness.MergeLoInvariant
public import Theorem.CPythonListsort.Code.Correctness.MergeHiInvariant
open CPythonListsort
public section


/--
[mergeLoTargetEntries_eq_mergeHiTargetEntries](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Correctness/MergeTargetConsistency.lean)
-/
@[path]
private lemma main
  {alpha : Type u}
  {nu : Type v}
  {lt : BoolComparator alpha}
  {call : MergeAtCall (Occurrence alpha) nu} :
-- imply
  mergeLoTargetEntries lt call = mergeHiTargetEntries lt call :=
-- proof
  rfl


-- created on 2026-10-23
-- updated on 2026-11-30
