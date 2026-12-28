/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Assembly/Order.lean -/

module
public import Def.CPythonListsort.Code.Transcription.Comparator
public import Mathlib.Data.List.Sort
public import Def.CPythonListsort.Code.Assembly.Order
@[expose] public section


namespace CPythonListsort

universe u
/-- A value together with the position of that exact input occurrence. -/
structure Occurrence (α : Type u) where
  value : α
  origin : Nat
  deriving DecidableEq, Repr

end CPythonListsort
