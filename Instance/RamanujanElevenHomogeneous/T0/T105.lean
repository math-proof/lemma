module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousOneHundredFive :
    RamanujanElevenHomogeneous 0 (105 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 105

end MetaMathlibExt
