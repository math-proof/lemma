/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/CountRun.lean -/

module
public import Def.CPythonListsort.Code.Transcription.MergeState.Part3
public import Def.CPythonListsort.Code.Transcription.ReverseSlice
public import Def.CPythonListsort.Code.Transcription.CountRun.Part2
@[expose] public section


namespace CPythonListsort

universe u v w x
variable {κ : Type u} {ν : Type v}
/-- Result of reversing the last completed operational-equivalence block. -/
structure ReverseEqualResult (κ : Type u) (ν : Type v) where
  slice : SortSlice κ ν
  fuelExhausted : Bool

end CPythonListsort
