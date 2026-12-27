module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousFour :
    RamanujanElevenHomogeneous 0 (4 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 4

end MetaMathlibExt
