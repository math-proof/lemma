module
public import Mathlib.NumberTheory.NumberField.ClassNumber
@[expose] public section


namespace IdealFactorization

open UniqueFactorizationMonoid NumberField in
instance classGroup_finite (K : Type*) [Field K] [NumberField K] :
    Finite (ClassGroup (𝓞 K)) :=
  inferInstance

end IdealFactorization
