module
public import Instance.Ring.LucasLehmerSeed_X
@[expose] public section


namespace MetaMathlibExt

instance lucasLehmerSeed_commRing (s₁ : ℤ) (q : ℕ) :
    CommRing (lucasLehmerSeed_X s₁ q) :=
  { lucasLehmerSeed_ring s₁ q with
    mul_comm := fun x y => by
      apply lucasLehmerSeed_X_ext <;> simp <;> ring }

end MetaMathlibExt
