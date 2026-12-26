module
public import Def.NumberTheory.LucasLehmerAcceptableSeed
@[expose] public section


namespace MetaMathlibExt

instance lucasLehmerSeed_one (s₁ : ℤ) (q : ℕ) : One (lucasLehmerSeed_X s₁ q) where
  one := (1, 0)

end MetaMathlibExt
