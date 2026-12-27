module
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Instance.v1.Atlas.NumberTheoryI.code.GroupCohomology
@[expose] public section


namespace GroupCohomology

universe u
open CategoryTheory
variable {k : Type u} [CommRing k] {G : Type u} [Group G]
class IsAdditiveFunctor {C : Type*} {D : Type*} [Category C] [Category D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) extends F.Additive

end GroupCohomology
