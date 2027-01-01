module
public import Instance.v1.Atlas.NumberTheoryI.code.RayClassFields
public import Abbrev.v1.Atlas.NumberTheoryI.code.RayClassFields
@[expose] public section


namespace RayClassField

abbrev CoprimePrimes.{u} (K : Type u) [Field K] [NumberField K] (𝔪 : Modulus K) :=
  {𝔭 : FinitePlace K // 𝔪 (Place.finite 𝔭) = 0}

end RayClassField
