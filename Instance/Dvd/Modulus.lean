module
public import Def.NumberTheory.NumberField.RayClass.Modulus
@[expose] public section


namespace NumberField.Modulus

section

variable {K : Type*} [Field K] [NumberField K]

instance : Dvd (Modulus K) := ⟨divides⟩

end

end NumberField.Modulus
