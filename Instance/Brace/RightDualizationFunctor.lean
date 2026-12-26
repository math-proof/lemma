module
public import Instance.IsEquivalenceRightDualizationFunctor
@[expose] public section
open CategoryTheory MonoidalCategory Limits Opposite


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The right dualization functor preserves all limits, since it is an equivalence. -/
noncomputable instance rightDualizationFunctor_preservesLimits :
    PreservesLimitsOfSize.{v, v} (rightDualizationFunctor (C := C)) :=
  inferInstance

/-- The right dualization functor preserves all colimits, since it is an equivalence. -/
noncomputable instance rightDualizationFunctor_preservesColimits :
    PreservesColimitsOfSize.{v, v} (rightDualizationFunctor (C := C)) :=
  inferInstance

end

end CategoryTheory
