module
public import Theorem.NumberTheory.LucasLehmerAcceptableSeed.Part3
@[expose] public section


namespace MetaMathlibExt

instance lucasLehmerSeed_monoid (s₁ : ℤ) (q : ℕ) :
    Monoid (lucasLehmerSeed_X s₁ q) :=
  { lucasLehmerSeed_mul s₁ q, lucasLehmerSeed_one s₁ q with
    mul_assoc := fun x y z => by
      apply lucasLehmerSeed_X_ext <;> simp [lucasLehmerSeed_D] <;> ring
    one_mul := fun x => by
      apply lucasLehmerSeed_X_ext <;> simp
    mul_one := fun x => by
      apply lucasLehmerSeed_X_ext <;> simp }

end MetaMathlibExt
