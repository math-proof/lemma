module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousOneHundredForty :
    RamanujanElevenHomogeneous 0 (140 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 140

end MetaMathlibExt
