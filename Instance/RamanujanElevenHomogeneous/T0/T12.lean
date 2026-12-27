module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousTwelve :
    RamanujanElevenHomogeneous 0 (12 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 12

end MetaMathlibExt
