/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/DualCategory.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Structure.CategoryTheory.DrinfeldCenterHalfBraidingObj.Type.All.All_GgEqGg_HomHalfBraiding.All_GgGgGg_Inv_HomHalfBraiding
@[expose] public section


namespace CategoryTheory

universe v u
open Category MonoidalCategory LeftModCat Limits
variable (C : Type u) [Category.{v} C] [MonoidalCategory C]
variable (M : Type u) [Category.{v} M] [LeftModuleCategory C M]
/-- A morphism between half-braiding objects of the Drinfeld center: a morphism of the
underlying objects compatible with the half-braiding isomorphisms. -/
structure DrinfeldCenterHalfBraidingHom {C : Type u} [Category.{v} C] [MonoidalCategory C]
    (P Q : DrinfeldCenterHalfBraidingObj C) where
  hom : P.X ⟶ Q.X
  comm : ∀ (V : C),
    (V ◁ hom) ≫ (Q.halfBraiding V).hom = (P.halfBraiding V).hom ≫ (hom ▷ V)

end CategoryTheory
