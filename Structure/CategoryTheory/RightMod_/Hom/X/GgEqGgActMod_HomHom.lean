/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/AlgebrasInCategories.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.CategoryTheory.Monoidal.Mon_
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Monoidal.Category
public import Structure.v1.Atlas.TensorCategories.code.ModuleCategory.Part2
public import Abbrev.CategoryTheory.TypeMax.Definition_2_2_1
public import Def.v1.Atlas.TensorCategories.code.AlgebrasInCategories
@[expose] public section


namespace CategoryTheory

universe v u
open Category MonoidalCategory MonObj
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (A : C) [MonObj A]
variable {A}
/-- A morphism in the category of right `A`-modules: an underlying morphism `hom` in `C`
that intertwines the right `A`-actions on the source and target. -/
@[ext]
structure RightMod_.Hom (M N : RightMod_ A) where
  hom : M.X ⟶ N.X
  comm : M.mod.act ≫ hom = (hom ▷ A) ≫ N.mod.act := by aesop_cat

end CategoryTheory
