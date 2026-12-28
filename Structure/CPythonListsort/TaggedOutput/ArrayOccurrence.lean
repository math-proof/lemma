/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/Order.lean -/

module
public import Def.CPythonListsort.Code.Transcription.Comparator
public import Mathlib.Data.List.Sort
public import Def.CPythonListsort.Code.Assembly.Order.Part3
@[expose] public section


namespace CPythonListsort

universe u
/-- A modeled output whose occurrence tags have travelled with its values. -/
structure TaggedOutput (α : Type u) where
  occurrences : Array (Occurrence α)
  deriving DecidableEq, Repr

end CPythonListsort
