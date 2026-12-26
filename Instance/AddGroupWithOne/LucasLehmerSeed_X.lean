module
public import Theorem.NumberTheory.LucasLehmerAcceptableSeed.Part4
@[expose] public section


namespace MetaMathlibExt

instance lucasLehmerSeed_addGroupWithOne (s₁ : ℤ) (q : ℕ) :
    AddGroupWithOne (lucasLehmerSeed_X s₁ q) :=
  { lucasLehmerSeed_monoid s₁ q, lucasLehmerSeed_addCommGroup s₁ q,
      lucasLehmerSeed_natCast s₁ q with
    natCast_zero := by
      apply lucasLehmerSeed_X_ext <;> simp
    natCast_succ := fun _ => by
      apply lucasLehmerSeed_X_ext <;> simp
    intCast n := (n, 0)
    intCast_ofNat := fun _ => by
      apply lucasLehmerSeed_X_ext <;> simp
    intCast_negSucc := fun _ => by
      apply lucasLehmerSeed_X_ext <;> simp }

end MetaMathlibExt
