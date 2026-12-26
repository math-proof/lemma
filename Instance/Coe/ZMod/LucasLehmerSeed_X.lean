module
public import Instance.Ring.LucasLehmerSeed_X
public import Instance.CharP.LucasLehmerSeed_X.Type
@[expose] public section


namespace MetaMathlibExt

instance lucasLehmerSeed_coeZMod (s₁ : ℤ) (q : ℕ) :
    Coe (ZMod q) (lucasLehmerSeed_X s₁ q) where
  coe := ZMod.castHom dvd_rfl (lucasLehmerSeed_X s₁ q)

end MetaMathlibExt
