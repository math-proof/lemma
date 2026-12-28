/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/CPythonListsort/Code/Transcription/MergeAt.lean -/

module
public import Structure.CPythonListsort.Code.Transcription.MergeState.Part3
public import Structure.CPythonListsort.Code.Transcription.Gallop
@[expose] public section


namespace CPythonListsort

universe u v w x
variable {κ : Type u} {ν : Type v}
/-- The exact source values retained at a post-trimming merge call site.  The
original selected runs and both gallop results are intentionally retained so
assembly proofs can connect trimming monotonicity to the gallop safety
theorems rather than to the defensive checks in `prepareMergeAt?`. -/
structure MergeAtCall (κ : Type u) (ν : Type v) where
  state : MergeState κ ν
  ssa : Int
  ssb : Int
  na : Nat
  nb : Nat
  left : PendingRun
  right : PendingRun
  firstB : SortSliceEntry κ ν
  lastA : SortSliceEntry κ ν
  trimA : GallopResult
  trimB : GallopResult

end CPythonListsort
