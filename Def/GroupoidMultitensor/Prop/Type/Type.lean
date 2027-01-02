module
public import Mathlib.CategoryTheory.Monoidal.Functor
@[expose] public section
open CategoryTheory


namespace GroupoidMultitensor

/-- Monoidal structure on `ProductMatrixGroupVecData` combining matrix multiplication and the
group multiplications of the components. -/
def AreMonoidallyEquivalent (C : Type*) [Category C] [MonoidalCategory C]
    (D : Type*) [Category D] [MonoidalCategory D] : Prop :=
  ∃ (E : C ≌ D), Nonempty (E.functor.LaxMonoidal)

end GroupoidMultitensor
