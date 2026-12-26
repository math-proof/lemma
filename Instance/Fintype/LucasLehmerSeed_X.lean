module
public import Def.NumberTheory.LucasLehmerAcceptableSeed
@[expose] public section


namespace MetaMathlibExt

instance lucasLehmerSeed_fintype (s₁ : ℤ) (q : ℕ) [NeZero q] :
    Fintype (lucasLehmerSeed_X s₁ q) :=
  inferInstanceAs (Fintype (ZMod q × ZMod q))

end MetaMathlibExt
