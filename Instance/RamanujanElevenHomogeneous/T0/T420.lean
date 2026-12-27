module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousFourHundredTwenty :
    RamanujanElevenHomogeneous 0 (420 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 420

end MetaMathlibExt
