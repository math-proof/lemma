module
public import Mathlib
@[expose] public section


namespace RayClassField

abbrev Prime' (K : Type*) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)

end RayClassField
