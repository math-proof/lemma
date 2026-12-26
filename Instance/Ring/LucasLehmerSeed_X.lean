module
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LucasLehmer
public import Theorem.NumberTheory.LucasLehmerAcceptableSeed.Part4
public import Instance.AddGroupWithOne.LucasLehmerSeed_X
@[expose] public section


namespace MetaMathlibExt

instance lucasLehmerSeed_ring (s₁ : ℤ) (q : ℕ) : Ring (lucasLehmerSeed_X s₁ q) :=
  { lucasLehmerSeed_addGroupWithOne s₁ q, lucasLehmerSeed_addCommGroup s₁ q,
      lucasLehmerSeed_monoid s₁ q with
    left_distrib := fun x y z => by
      apply lucasLehmerSeed_X_ext <;> simp <;> ring
    right_distrib := fun x y z => by
      apply lucasLehmerSeed_X_ext <;> simp <;> ring
    mul_zero := fun x => by
      apply lucasLehmerSeed_X_ext <;> simp
    zero_mul := fun x => by
      apply lucasLehmerSeed_X_ext <;> simp }

end MetaMathlibExt
