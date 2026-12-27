module
public import Instance.IsEquivalenceLeftDualizationFunctor
@[expose] public section
open CategoryTheory MonoidalCategory Limits Opposite


namespace CategoryTheory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- The left dualization functor preserves all limits, since it is an equivalence. -/
noncomputable instance leftDualizationFunctor_preservesLimits :
    PreservesLimitsOfSize.{v, v} (leftDualizationFunctor (C := C)) :=
  inferInstance

end

end CategoryTheory
