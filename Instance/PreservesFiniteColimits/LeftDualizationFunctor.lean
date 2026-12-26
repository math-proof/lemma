module
public import Instance.Brace.LeftDualizationFunctor
@[expose] public section
open CategoryTheory MonoidalCategory Limits Opposite


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The left dualization functor preserves finite colimits. -/
noncomputable instance leftDualizationFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (leftDualizationFunctor (C := C)) :=
  PreservesColimitsOfSize.preservesFiniteColimits _

end

end CategoryTheory
