module
public import Class.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruenceModEleven
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousJ (r : ℕ) :
    RamanujanElevenHomogeneous r (ramanujanElevenJ r) :=
  ⟨ramanujanElevenJ_supported r⟩

end MetaMathlibExt
