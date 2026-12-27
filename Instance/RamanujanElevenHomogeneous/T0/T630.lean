module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousSixHundredThirty :
    RamanujanElevenHomogeneous 0 (630 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 630

end MetaMathlibExt
