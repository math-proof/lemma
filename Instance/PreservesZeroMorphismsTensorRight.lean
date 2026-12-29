module
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
@[expose] public section
open CategoryTheory MonoidalCategory Category CategoryTheory.Limits


namespace TensorCategories

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C]
  [MonoidalPreadditive C] [RigidCategory C] [BraidedCategory C]

/-- Right tensoring by an object preserves zero morphisms in a monoidal preadditive
category, supplying the `PreservesZeroMorphisms` instance for `tensorRight`. -/
instance tensorRight_preservesZeroMorphisms (Y : C) :
    (tensorRight Y).PreservesZeroMorphisms where
  map_zero _ _ := MonoidalPreadditive.zero_whiskerRight

end

end TensorCategories
