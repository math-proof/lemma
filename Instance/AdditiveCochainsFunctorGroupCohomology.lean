module
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
@[expose] public section


namespace GroupCohomology

section

variable {k : Type u} [CommRing k] {G : Type u} [Group G]

instance cochainsFunctor_additive (k G : Type u) [CommRing k] [Group G] :
    (groupCohomology.cochainsFunctor k G).Additive := inferInstance

end

end GroupCohomology
