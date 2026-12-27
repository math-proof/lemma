module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousSix :
    RamanujanElevenHomogeneous 0 (6 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 6

end MetaMathlibExt
