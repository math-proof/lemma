module
public import Class.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruenceModEleven
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousNatCast (n : ℕ) :
    RamanujanElevenHomogeneous 0 (n : PowerSeries (ZMod 11)) := by
  constructor
  simpa only [map_natCast] using ramanujanElevenSupported_C (n : ZMod 11)

end MetaMathlibExt
