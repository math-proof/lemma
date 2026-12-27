module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousThirtyFive :
    RamanujanElevenHomogeneous 0 (35 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 35

end MetaMathlibExt
