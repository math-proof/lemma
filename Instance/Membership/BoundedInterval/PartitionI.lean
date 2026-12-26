module
public import Structure.Analysis.Section_11_1
@[expose] public section


namespace Chapter11

instance Partition.instMembership (I: BoundedInterval) : Membership BoundedInterval (Partition I) where
  mem P J := J ∈ P.intervals

end Chapter11
