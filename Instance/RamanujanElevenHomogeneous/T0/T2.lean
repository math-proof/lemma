module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousTwo :
    RamanujanElevenHomogeneous 0 (2 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 2

end MetaMathlibExt
