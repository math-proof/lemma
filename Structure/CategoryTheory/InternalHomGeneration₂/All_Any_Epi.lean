/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Theorem_2_11_2.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Equivalence
public import Instance.v1.Atlas.TensorCategories.code.Theorem_2_11_2
public import Structure.CategoryTheory.InternalHomData₂.Type.Functor.AlgObj₂.FunctorModC₂endAlg.FunctorModC₂endAlg.ActOnGen
public import Structure.CategoryTheory.InternalHomRightExact₂.All_FunctionEpiS
@[expose] public section


namespace CategoryTheory

universe v₁ v₂ u₁ u₂
open Category MonoidalCategory
/-- Generation hypothesis: every object of `M` admits an epimorphism from some
`X ⊗ M` (i.e. `hom.actOnGen.obj X`). -/
structure InternalHomGeneration₂
    {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {M : Type u₂} [Category.{v₂} M]
    (hom : InternalHomData₂ C M) : Prop where
  generation : ∀ (N : M), ∃ (X : C) (f : hom.actOnGen.obj X ⟶ N), Epi f

end CategoryTheory
