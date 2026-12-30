module
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
@[expose] public section
open CategoryTheory


namespace GroupCohomology

open CategoryTheory.Limits CategoryTheory.ShortComplex in
abbrev IsLeftExactFunctor {C' D' : Type*} [Category C'] [Category D']
    (F : CategoryTheory.Functor C' D') : Prop :=
  PreservesFiniteLimits F

open CategoryTheory.Limits CategoryTheory.ShortComplex in
abbrev IsRightExactFunctor {C' D' : Type*} [Category C'] [Category D']
    (F : CategoryTheory.Functor C' D') : Prop :=
  PreservesFiniteColimits F

end GroupCohomology
