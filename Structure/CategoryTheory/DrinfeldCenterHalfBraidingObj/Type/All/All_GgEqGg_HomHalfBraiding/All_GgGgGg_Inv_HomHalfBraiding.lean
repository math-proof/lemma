/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/DualCategory.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib
public import Class.CategoryTheory.LeftModuleCategory.Type.Category.MonoidalCategory.Type.Category
@[expose] public section


namespace CategoryTheory

universe v u
open Category MonoidalCategory LeftModCat Limits
variable (C : Type u) [Category.{v} C] [MonoidalCategory C]
variable (M : Type u) [Category.{v} M] [LeftModuleCategory C M]
/-- The enveloping monoidal category `C ⊠ C^{op}` of a monoidal category `C`. -/
structure DrinfeldCenterHalfBraidingObj (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  X : C
  halfBraiding : ∀ (V : C), (V ⊗ X) ≅ (X ⊗ V)
  halfBraiding_natural : ∀ {V₁ V₂ : C} (f : V₁ ⟶ V₂),
    (f ▷ X) ≫ (halfBraiding V₂).hom = (halfBraiding V₁).hom ≫ (X ◁ f)
  halfBraiding_tensor : ∀ (V W : C),
    (halfBraiding (V ⊗ W)).hom =
      (α_ V W X).hom ≫ (V ◁ (halfBraiding W).hom) ≫ (α_ V X W).inv ≫
        ((halfBraiding V).hom ▷ W) ≫ (α_ X V W).hom

end CategoryTheory
