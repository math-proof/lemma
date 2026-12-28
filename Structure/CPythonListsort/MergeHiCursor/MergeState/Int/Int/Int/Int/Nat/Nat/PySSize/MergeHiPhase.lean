/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeHi.lean -/

module
public import Def.CPythonListsort.Code.Transcription.Gallop.Part2
public import Structure.CPythonListsort.Code.Transcription.MergeState.Part3
public import Def.CPythonListsort.Code.Transcription.MergeMemory.Part3
public import Structure.CPythonListsort.MergeHiResult.MergeState.Int.Bool
public import Inductive.CPythonListsort.MergeHiPhase.straightNatNat.gallopingNatNat
@[expose] public section


namespace CPythonListsort

universe u v w x
variable {κ : Type u} {ν : Type v}
structure MergeHiCursor (κ : Type u) (ν : Type v) where
  state : MergeState κ ν
  dest : Int
  ssa : Int
  ssb : Int
  basea : Int
  na : Nat
  nb : Nat
  minGallop : PySSize
  phase : MergeHiPhase

end CPythonListsort
