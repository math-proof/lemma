module
public import Def.CPythonListsort.Code.Transcription.Gallop.Part2
public import Structure.CPythonListsort.Code.Transcription.MergeState.Part3
public import Structure.CPythonListsort.MergeLoMachine.MergeState.Int.Nat.Int.Nat.Nat.PySSize
@[expose] public section


/-- The loop fuel stays strictly ahead of the number of unmerged cells. -/
def Nat.MergeLoFuelInvariant {κ : Type u} {ν : Type v}
    (fuel : Nat) (machine : CPythonListsort.MergeLoMachine κ ν) : Prop :=
  machine.na + machine.nb < fuel
