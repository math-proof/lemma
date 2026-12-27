module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousEight :
    RamanujanElevenHomogeneous 0 (8 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 8

end MetaMathlibExt
