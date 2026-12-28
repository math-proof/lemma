module
public import Structure.CPythonListsort.Code.Transcription.MergeLo.Part2
@[expose] public section


/-- The loop fuel stays strictly ahead of the number of unmerged cells. -/
def Nat.MergeLoFuelInvariant {κ : Type u} {ν : Type v}
    (fuel : Nat) (machine : CPythonListsort.MergeLoMachine κ ν) : Prop :=
  machine.na + machine.nb < fuel
