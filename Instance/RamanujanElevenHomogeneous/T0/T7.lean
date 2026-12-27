module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousSeven :
    RamanujanElevenHomogeneous 0 (7 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 7

end MetaMathlibExt
