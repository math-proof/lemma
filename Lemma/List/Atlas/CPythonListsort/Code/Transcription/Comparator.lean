module

public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.CPythonListsort.Code.Transcription.Comparator

public section

open CPythonListsort


/--
[iflt_eq](https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/Comparator.lean)
-/
@[path]
private lemma main
  {lt : BoolComparator α}
  {x y : α} :
-- imply
  iflt lt x y = lt x y :=
-- proof
  rfl


-- created on 2026-10-23

public alias CPythonListsort.iflt_eq := List.Atlas.CPythonListsort.Code.Transcription.Comparator
