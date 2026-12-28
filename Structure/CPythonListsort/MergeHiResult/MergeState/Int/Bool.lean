/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeHi.lean -/

module
public import Def.CPythonListsort.Code.Transcription.Gallop.Part2
public import Structure.CPythonListsort.Code.Transcription.MergeState.Part3
@[expose] public section


namespace CPythonListsort

universe u v w x
variable {κ : Type u} {ν : Type v}
/-- Observable result of `merge_hi`.  The fuel flag is separate from C's
return code so the adequacy layer can prove that the chosen bound suffices. -/
structure MergeHiResult (κ : Type u) (ν : Type v) where
  state : MergeState κ ν
  returnCode : Int
  fuelExhausted : Bool

end CPythonListsort
