module
public import Instance.Brace.RightDualizationFunctor
@[expose] public section
open CategoryTheory MonoidalCategory Limits Opposite


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The right dualization functor preserves finite colimits. -/
noncomputable instance rightDualizationFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (rightDualizationFunctor (C := C)) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

end

end CategoryTheory
