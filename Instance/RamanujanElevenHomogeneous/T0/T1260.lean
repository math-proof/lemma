module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousOneThousandTwoHundredSixty :
    RamanujanElevenHomogeneous 0 (1260 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 1260

end MetaMathlibExt
