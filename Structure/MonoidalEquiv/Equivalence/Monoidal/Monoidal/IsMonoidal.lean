/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Twists.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Structure.v1.Atlas.TensorCategories.code.QuasiTensorFunctor.Part3
public import Lemma.Category.Atlas.v1.TensorCategories.code.QuasiTensorFunctor
public import Theorem.Category.Atlas.v1.TensorCategories.code.MonoidalFunctorsCohomology
public import Abbrev.v1.Atlas.TensorCategories.code.QuasiBialgebra
public import Def.v1.Atlas.TensorCategories.code.MonoidalFunctorsCohomology.Part5
public import Def.v1.Atlas.TensorCategories.code.Twists.Part4
@[expose] public section
open scoped TensorProduct
open CategoryTheory TensorCategories


universe u
open CategoryTheory
/-- Bundled monoidal equivalence between monoidal categories taking instance
parameters explicitly: an equivalence whose functors in both directions are
monoidal and whose adjunction unit/counit are monoidal natural transformations. -/
structure MonoidalEquiv
    (C : Type*) (D : Type*)
    (instCatC : Category C) (instMonC : @MonoidalCategory C instCatC)
    (instCatD : Category D) (instMonD : @MonoidalCategory D instCatD) where
  equiv : @Equivalence C D instCatC instCatD
  functorMonoidal : @Functor.Monoidal C instCatC instMonC D instCatD instMonD equiv.functor
  inverseMonoidal : @Functor.Monoidal D instCatD instMonD C instCatC instMonC equiv.inverse
  isMonoidal : @Equivalence.IsMonoidal C instCatC instMonC D instCatD instMonD
    equiv functorMonoidal inverseMonoidal
