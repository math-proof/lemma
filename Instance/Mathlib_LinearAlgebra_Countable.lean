-- Carved from Lemma/Definitions/Def_Mathlib_LinearAlgebra_Countable.lean: instance decls only.

module

public import Mathlib

@[expose] public section

section


instance (K : Type*) [Field K] [NumberField K] : Countable K := by
  haveI : FiniteDimensional ℚ K := NumberField.to_finiteDimensional
  let b := Module.finBasis ℚ K
  exact Countable.of_equiv (Fin (Module.finrank ℚ K) → ℚ) b.equivFun.toEquiv.symm

end
