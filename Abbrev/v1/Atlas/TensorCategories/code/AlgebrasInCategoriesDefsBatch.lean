/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/AlgebrasInCategoriesDefsBatch.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Structure.v1.Atlas.TensorCategories.code.ModuleCategory.Part2
public import Abbrev.CategoryTheory.TypeMax.Definition_2_2_1
public import Def.v1.Atlas.TensorCategories.code.ExactModuleCategory.Part4
public import Theorem.Category.Atlas.v1.TensorCategories.code.ExactModuleCategory
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Mod_
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
@[expose] public section

set_option maxHeartbeats 800000

universe v u


namespace CategoryTheory

open Category MonoidalCategory MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An algebra in a multitensor category `C` is a triple `(A, m, u)` where `A : C` and
`m : A ⊗ A → A`, `u : 1 → A` are morphisms satisfying associativity and unit axioms.
Identified here with Mathlib's `Mon C` of monoid objects. -/
abbrev Definition_2_9_1_AlgebraInMonoidalCategory := Mon C

end CategoryTheory
