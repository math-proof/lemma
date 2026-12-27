module
public import Mathlib.CategoryTheory.Monoidal.Opposite
@[expose] public section
open CategoryTheory MonoidalCategory Category


namespace TensorCategories

/-- Definition 1.4.5 (alias): packages a `Functor.Monoidal` instance for a functor
between monoidal categories. -/
abbrev Definition_1_4_5_MonoidalFunctor
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    (F : Functor C D) [hF : F.Monoidal] : Functor.Monoidal F :=
  hF

end TensorCategories
