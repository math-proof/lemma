/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeLo.lean -/

module
public import Def.CPythonListsort.Code.Transcription.Gallop.Part2
public import Structure.CPythonListsort.Code.Transcription.MergeState.Part3
@[expose] public section


namespace CPythonListsort

universe u v w x
variable {κ : Type u} {ν : Type v}
structure MergeLoMachine (κ : Type u) (ν : Type v) where
  state : MergeState κ ν
  dest : Int
  aPos : Nat
  bPos : Int
  na : Nat
  nb : Nat
  minGallop : PySSize

end CPythonListsort
