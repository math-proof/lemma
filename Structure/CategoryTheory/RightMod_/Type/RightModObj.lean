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
public import Abbrev.v1.Atlas.TensorCategories.code.AlgebrasInCategories
@[expose] public section


namespace CategoryTheory

universe v u
open Category MonoidalCategory MonObj
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (A : C) [MonObj A]
/-- A right module over the algebra `A` packaged as a bundled structure: an underlying
object `X : C` together with a right action `mod : RightModObj A X`. -/
structure RightMod_ where
  X : C
  mod : RightModObj A X

end CategoryTheory
