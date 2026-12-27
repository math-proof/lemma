/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GroupoidMultitensor.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.GradedObject
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.Algebra.Pi
public import Def.v1.Atlas.TensorCategories.code.GroupoidMultitensor.Part3
public import Structure.GroupoidMultitensor.MatrixVecData.FunctionFin_Function_Type.All_AddCommMonoidComponent.All_Module_Component

@[expose] public section

set_option maxHeartbeats 800000

open CategoryTheory

universe u v w


namespace GroupoidMultitensor

attribute [instance] FiniteGroupoidData.finObj FiniteGroupoidData.finMor

attribute [instance] FiniteGroupoidData.decEqObj FiniteGroupoidData.decEqMor

attribute [instance] GroupoidGradedVecData.instAddCommMonoid GroupoidGradedVecData.instModule

attribute [instance] MatrixVecData.instAddCommMonoid MatrixVecData.instModule

/-- Category structure on `MatrixVecData k n`: morphisms are entrywise linear maps. -/
@[reducible]
def matVecCategoryInstance (k : Type w) [Field k] (n : ℕ) :
    Category.{w} (MatrixVecData k n) where
  Hom V W := ∀ i j, V.component i j →ₗ[k] W.component i j
  id V i j := LinearMap.id
  comp f g i j := (g i j).comp (f i j)
  id_comp f := by funext i j; simp [LinearMap.comp_id]
  comp_id f := by funext i j; simp [LinearMap.id_comp]
  assoc f g h := by funext i j; rfl

end GroupoidMultitensor
