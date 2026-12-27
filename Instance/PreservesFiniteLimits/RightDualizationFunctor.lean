module
public import Instance.IsEquivalenceRightDualizationFunctor
public import Instance.PreservesLimitsOfSize.RightDualizationFunctor
public import Instance.PreservesColimitsOfSize.RightDualizationFunctor
@[expose] public section
open CategoryTheory MonoidalCategory Limits Opposite


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The right dualization functor preserves finite limits. -/
noncomputable instance rightDualizationFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (rightDualizationFunctor (C := C)) :=
  PreservesLimitsOfSize.preservesFiniteLimits _

end

end CategoryTheory
