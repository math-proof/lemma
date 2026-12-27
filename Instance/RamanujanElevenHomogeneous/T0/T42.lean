module
public import Instance.RamanujanElevenHomogeneous.T0.Type
@[expose] public section


namespace MetaMathlibExt

instance ramanujanElevenHomogeneousFortyTwo :
    RamanujanElevenHomogeneous 0 (42 : PowerSeries (ZMod 11)) :=
  ramanujanElevenHomogeneousNatCast 42

end MetaMathlibExt
