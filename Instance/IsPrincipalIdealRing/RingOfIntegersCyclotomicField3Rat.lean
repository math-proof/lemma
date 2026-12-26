module
public import Instance.MathlibExtTest.NumberTheory.Cyclotomic.CubicResidueSymbol
@[expose] public section


namespace MetaMathlibExtTest

section

variable {K : Type*} [Field K] [NumberField K]
variable {zeta : K} (hZeta : IsPrimitiveRoot zeta 3)

instance instThreePID :
    IsPrincipalIdealRing
      (NumberField.RingOfIntegers (CyclotomicField 3 ℚ)) :=
  IsCyclotomicExtension.Rat.three_pid (K := CyclotomicField 3 ℚ)

end

end MetaMathlibExtTest
