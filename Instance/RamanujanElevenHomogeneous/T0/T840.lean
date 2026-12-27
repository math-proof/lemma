module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousEightHundredForty :
    RamanujanElevenHomogeneous 0 (840 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 840

end MetaMathlibExt
