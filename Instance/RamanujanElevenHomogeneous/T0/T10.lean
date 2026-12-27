module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousTen :
    RamanujanElevenHomogeneous 0 (10 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 10

end MetaMathlibExt
