module
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
@[expose] public section
open CategoryTheory


namespace GroupCohomology

abbrev LeftExact (C' D' : Type*) [Category C'] [Category D'] :=
  LeftExactFunctor C' D'

abbrev RightExact (C' D' : Type*) [Category C'] [Category D'] :=
  RightExactFunctor C' D'

end GroupCohomology
