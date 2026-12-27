module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousTwentyOne :
    RamanujanElevenHomogeneous 0 (21 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 21

end MetaMathlibExt
