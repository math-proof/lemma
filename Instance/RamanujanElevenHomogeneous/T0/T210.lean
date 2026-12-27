module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousTwoHundredTen :
    RamanujanElevenHomogeneous 0 (210 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 210

end MetaMathlibExt
