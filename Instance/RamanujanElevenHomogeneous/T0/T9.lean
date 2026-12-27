module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousNine :
    RamanujanElevenHomogeneous 0 (9 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 9

end MetaMathlibExt
