module
import all Def.v1.Atlas.TensorCategories.code.DualCategory.Part2
public import Mathlib.CategoryTheory.Monoidal.Category
public import Structure.v1.Atlas.TensorCategories.code.ModuleCategory.Part2
public import Abbrev.CategoryTheory.TypeMax.Definition_2_2_1
public import Def.v1.Atlas.TensorCategories.code.ExactModuleCategory.Part4
public import Theorem.Category.Atlas.v1.TensorCategories.code.ExactModuleCategory
public import Abbrev.v1.Atlas.TensorCategories.code.IndecomposableModuleCat
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon_
public import Theorem.v1.Atlas.TensorCategories.code.DualCategory.Part3
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/DualCategory.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
universe v u


namespace CategoryTheory

open Category MonoidalCategory LeftModCat Limits

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

variable (M : Type u) [Category.{v} M] [LeftModuleCategory C M]

namespace DualCatObj

variable {C M}


/-- Associator isomorphism for the monoidal structure on `DualCatObj C M` induced by
composition of module endofunctors. -/
@[expose]
def dualAssociator (F₁ F₂ F₃ : DualCatObj C M) :
    compModuleFunctor (compModuleFunctor F₁ F₂) F₃ ≅
    compModuleFunctor F₁ (compModuleFunctor F₂ F₃) where
  hom := Hom.mk
    (NatTrans.mk (fun N => 𝟙 _) (fun _ _ _ => by
      dsimp [compModuleFunctor]
      simp))
    (fun X N => by
      rw [compModuleFunctor_assoc_strIso]
      dsimp [compModuleFunctor]
      simp [LeftModuleCategory.actWhiskerLeft_id])
  inv := Hom.mk
    (NatTrans.mk (fun N => 𝟙 _) (fun _ _ _ => by
      dsimp [compModuleFunctor]
      simp))
    (fun X N => by
      rw [← compModuleFunctor_assoc_strIso]
      dsimp [compModuleFunctor]
      simp [LeftModuleCategory.actWhiskerLeft_id])
  hom_inv_id := Hom.ext' (by
    ext N
    exact Category.id_comp (𝟙 (F₃.toFunctor.obj (F₂.toFunctor.obj (F₁.toFunctor.obj N)))))
  inv_hom_id := Hom.ext' (by
    ext N
    exact Category.id_comp (𝟙 (F₃.toFunctor.obj (F₂.toFunctor.obj (F₁.toFunctor.obj N)))))

end DualCatObj
end CategoryTheory
