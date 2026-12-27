module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousThree :
    RamanujanElevenHomogeneous 0 (3 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 3

end MetaMathlibExt
