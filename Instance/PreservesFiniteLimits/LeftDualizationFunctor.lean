module
public import Instance.IsEquivalenceLeftDualizationFunctor
public import Instance.PreservesLimitsOfSize.LeftDualizationFunctor
public import Instance.PreservesColimitsOfSize.LeftDualizationFunctor
@[expose] public section
open CategoryTheory MonoidalCategory Limits Opposite


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The left dualization functor preserves finite limits. -/
noncomputable instance leftDualizationFunctor_preservesFiniteLimits :
    PreservesFiniteLimits (leftDualizationFunctor (C := C)) :=
  PreservesLimitsOfSize.preservesFiniteLimits _

end

end CategoryTheory
