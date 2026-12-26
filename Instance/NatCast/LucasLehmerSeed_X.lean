module
public import Def.NumberTheory.LucasLehmerAcceptableSeed
@[expose] public section


namespace MetaMathlibExt

instance lucasLehmerSeed_natCast (s₁ : ℤ) (q : ℕ) :
    NatCast (lucasLehmerSeed_X s₁ q) where
  natCast n := (n, 0)

end MetaMathlibExt
