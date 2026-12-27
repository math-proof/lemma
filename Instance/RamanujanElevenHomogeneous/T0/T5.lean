module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousFive :
    RamanujanElevenHomogeneous 0 (5 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 5

end MetaMathlibExt
