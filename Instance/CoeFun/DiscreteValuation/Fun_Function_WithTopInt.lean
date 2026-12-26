module
public import Structure.v1.Atlas.ArithmeticGeometry.code.PadicNumbers.Part3
@[expose] public section


namespace DiscreteValuation

section

variable {R : Type*} [CommRing R] (v : DiscreteValuation R)

instance : CoeFun (DiscreteValuation R) (fun _ => R → WithTop ℤ) where
  coe v := v.val

end

end DiscreteValuation
