module
public import Def.v1.Atlas.ArithmeticGeometry.code.PadicNumbers.Part3
@[expose] public section


namespace InverseLimit.NatInverseSystem

section

variable (S : NatInverseSystem)

noncomputable instance (p : ℕ) [Fact (Nat.Prime p)] :
    CommRing (zmodRingInverseSystem p).InverseLimitRing :=
  inferInstance

end

end InverseLimit.NatInverseSystem
