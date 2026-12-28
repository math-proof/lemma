/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/CountRun.lean -/

module
public import Def.CPythonListsort.Code.Transcription.MergeState.Part3
public import Def.CPythonListsort.Code.Transcription.ReverseSlice
public import Def.CPythonListsort.Code.Transcription.CountRun.Part3
@[expose] public section


namespace CPythonListsort

universe u v w x
variable {κ : Type u} {ν : Type v}
/-- Result of the bounded descending probe loop, including the unresolved
operational-equivalence suffix length. -/
structure DescendingScanResult (κ : Type u) (ν : Type v) where
  slice : SortSlice κ ν
  length : Nat
  equalTail : Nat
  fuelExhausted : Bool

end CPythonListsort
