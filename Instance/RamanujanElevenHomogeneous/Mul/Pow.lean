module
public import Class.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruenceModEleven
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousPow {r : ℕ}
    {f : PowerSeries (ZMod 11)} [hf : RamanujanElevenHomogeneous r f] (k : ℕ) :
    RamanujanElevenHomogeneous (k * r) (f ^ k) :=
  ⟨ramanujanElevenSupported_pow hf.supported k⟩

end MetaMathlibExt
