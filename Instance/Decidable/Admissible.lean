module
public import Def.CPythonListsort.Code.Transcription.SortSlice.Part3
@[expose] public section


namespace CPythonListsort.SortSlice.MemcpySource

instance {destination : SortSlice κ ν} (source : MemcpySource destination)
    (dst src : Int) (count : Nat) : Decidable (source.Admissible dst src count) :=
  match source with
  | .sameBacking => inferInstanceAs (Decidable (MemcpyRangesDisjoint dst src count))
  | .distinctBacking _ => isTrue trivial

end CPythonListsort.SortSlice.MemcpySource
