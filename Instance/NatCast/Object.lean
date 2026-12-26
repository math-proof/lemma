module
public import Instance.NatCast.Nat
@[expose] public section


namespace Chapter3

section

variable [SetTheory]

instance SetTheory.Object.instNatCast : NatCast Object where
  natCast n := (n:Nat).val

end

end Chapter3
