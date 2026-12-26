module
public import Instance.NatCast.Nat
@[expose] public section


namespace Chapter3

section

variable [SetTheory]

instance SetTheory.Object.instOfNat {n:ℕ} : OfNat Object n where
  ofNat := ((n:Nat):Object)

end

end Chapter3
