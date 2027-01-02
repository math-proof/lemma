module
public import Mathlib
@[expose] public section


namespace StatMech.BeffaraDC.SymmetricDomain

abbrev TwoCoordinateRemainder {E : Type*} (a b : E) (hab : a ≠ b) :=
  {j : {j : E // j ≠ a} // j ≠ (⟨b, hab.symm⟩ : {j : E // j ≠ a})}

end StatMech.BeffaraDC.SymmetricDomain
