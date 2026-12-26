module
public import Def.NumberTheory.LucasLehmerAcceptableSeed
@[expose] public section


namespace MetaMathlibExt

instance lucasLehmerSeed_mul (s₁ : ℤ) (q : ℕ) : Mul (lucasLehmerSeed_X s₁ q) where
  mul x y :=
    (x.1 * y.1 + lucasLehmerSeed_D s₁ q * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

end MetaMathlibExt
