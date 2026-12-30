module
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Structure.v1.Atlas.NumberTheoryI.code.GroupCohomology.Part3
public import Abbrev.GroupCohomology.Prop.Functor
public import Abbrev.GroupCohomology.TypeMax.Type.Type
public import Abbrev.ChainComplexDef.ChainObject_Add_1_ChainObject.Nat.ChainComplexRMod
@[expose] public section


namespace ChainHomotopy

abbrev ChainHomotopy {R : Type v} [Ring R] {C D : ChainComplexDef.ChainComplexRMod R} (f g : Quiver.Hom C D) := Homotopy f g

end ChainHomotopy
