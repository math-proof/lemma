module
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
@[expose] public section


namespace MetaMathlibExtTest

section

variable {K : Type*} [Field K] [NumberField K]
  [IsCyclotomicExtension {3} ℚ K]
variable {zeta : K} (hZeta : IsPrimitiveRoot zeta 3)

instance span_two_isPrime :
    (Ideal.span ({(2 : ℤ)} : Set ℤ)).IsPrime :=
  Ideal.isPrime_span_singleton_of_prime Int.prime_two

end

end MetaMathlibExtTest
