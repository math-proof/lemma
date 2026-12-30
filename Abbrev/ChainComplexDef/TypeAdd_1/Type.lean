module
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
@[expose] public section


namespace ChainComplexDef

abbrev ChainComplexRMod (R : Type v) [Ring R] := ChainComplex (ModuleCat.{v} R) ℕ

end ChainComplexDef
