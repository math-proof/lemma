module
public import Instance.IsEquivalenceRightDualizationFunctor
@[expose] public section
open CategoryTheory MonoidalCategory Limits Opposite


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The right dualization functor preserves all colimits, since it is an equivalence. -/
noncomputable instance rightDualizationFunctor_preservesColimits :
    PreservesColimitsOfSize.{v, v} (rightDualizationFunctor (C := C)) :=
  inferInstance

end

end CategoryTheory
