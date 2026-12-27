module
public import Class.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruenceModEleven
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousC (a : ZMod 11) :
    RamanujanElevenHomogeneous 0 (PowerSeries.C a) :=
  ⟨ramanujanElevenSupported_C a⟩

end MetaMathlibExt
