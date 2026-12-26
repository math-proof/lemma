module
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
@[expose] public section


namespace MetaMathlibExtTest

section

variable {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {3} ℚ K]
variable {zeta : K} (hZeta : IsPrimitiveRoot zeta 3)

instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

end

end MetaMathlibExtTest
