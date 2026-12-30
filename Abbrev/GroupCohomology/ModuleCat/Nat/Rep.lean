module
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
@[expose] public section


namespace GroupCohomology

noncomputable abbrev HomologyGroup {k : Type u} [CommRing k] {G : Type u} [Group G]
    (A : Rep k G) (n : ℕ) : ModuleCat k :=
  groupHomology A n

end GroupCohomology
