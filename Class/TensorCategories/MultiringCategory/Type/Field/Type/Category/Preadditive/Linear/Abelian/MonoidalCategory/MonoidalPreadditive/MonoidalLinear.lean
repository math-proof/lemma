module
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Def.v1.Atlas.TensorCategories.code.TensorExact.Part3
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Abbrev.v1.Atlas.TensorCategories.code.TensorCategoryDef
public import Class.TensorCategories.MultitensorCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear.RigidCategory
public import Class.TensorCategories.TensorCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear.RigidCategory
@[expose] public section
open CategoryTheory MonoidalCategory Limits


namespace TensorCategories

universe v u
/-- Definition 1.13.3: a multiring category is a locally finite `k`-linear abelian monoidal
category whose tensor product is biexact (preserves mono- and epimorphisms in both factors). -/
class MultiringCategory (k : Type*) [Field k] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear k C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    : Prop extends LocallyFiniteCategory k C where
  whiskerRight_mono : ∀ {X Y : C} (f : X ⟶ Y) [Mono f] (Z : C), Mono (f ▷ Z)
  whiskerLeft_mono : ∀ (Z : C) {X Y : C} (f : X ⟶ Y) [Mono f], Mono (Z ◁ f)
  whiskerRight_epi : ∀ {X Y : C} (f : X ⟶ Y) [Epi f] (Z : C), Epi (f ▷ Z)
  whiskerLeft_epi : ∀ (Z : C) {X Y : C} (f : X ⟶ Y) [Epi f], Epi (Z ◁ f)

end TensorCategories
