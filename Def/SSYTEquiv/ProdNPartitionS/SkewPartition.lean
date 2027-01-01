module
public import Def.Combinatorics.Young.SSYTEquiv
@[expose] public section


/-- Convert a SymmetricFunctions.SkewPartition to a SchurBasics-style skew partition
    (as a pair of NPartitions). -/
def SSYTEquiv.sfSkewPartition_to_SchurBasics {N : ℕ} [NeZero N]
    (s : SymmetricFunctions.SkewPartition N) :
    NPartition N × NPartition N :=
  (sfNPartition_to_SchurBasics s.outer, sfNPartition_to_SchurBasics s.inner)

