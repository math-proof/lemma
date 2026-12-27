module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousTwentyFour :
    RamanujanElevenHomogeneous 0 (24 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 24

end MetaMathlibExt
