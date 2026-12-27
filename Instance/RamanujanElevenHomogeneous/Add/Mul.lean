module
public import Class.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruenceModEleven
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousMul {r s : ℕ}
    {f g : PowerSeries (ZMod 11)} [hf : RamanujanElevenHomogeneous r f]
    [hg : RamanujanElevenHomogeneous s g] :
    RamanujanElevenHomogeneous (r + s) (f * g) :=
  ⟨ramanujanElevenSupported_mul hf.supported hg.supported⟩

end MetaMathlibExt
