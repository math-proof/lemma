module
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
@[expose] public section


namespace LongExactDerived

open CategoryTheory in
abbrev ProjectiveResolutionRMod {R : Type v} [Ring R] (M : ModuleCat.{v} R) :=
  ProjectiveResolution M

open CategoryTheory in
abbrev InjectiveResolutionRMod {R : Type v} [Ring R] (M : ModuleCat.{v} R) :=
  InjectiveResolution M

end LongExactDerived
