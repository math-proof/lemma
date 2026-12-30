module
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
@[expose] public section


namespace ChainHomotopy

abbrev CochainComplexRMod (R : Type v) [Ring R] := CochainComplex (ModuleCat.{v} R) ℕ

end ChainHomotopy
