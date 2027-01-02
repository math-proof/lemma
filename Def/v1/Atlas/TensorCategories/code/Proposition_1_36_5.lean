/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_36_5.lean -/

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
public import Structure.MonoidalEquiv.Equivalence.Monoidal.Monoidal.IsMonoidal
public import Lemma.Category.Atlas.v1.TensorCategories.code.Twists
public import Theorem.v1.Atlas.TensorCategories.code.Twists.Part2

@[expose] public section

open CategoryTheory TensorCategories

universe u


section Prop_1_36_5

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- Map from `H^2(G, k×)` to isomorphism classes of monoidal fiber functors on `Vec_G`,
sending a cohomology class `[J]` to the isomorphism class of the fiber functor twisted by
the cocycle `J`. -/
noncomputable def cocycleH2ToFiberFunctorClass :
    CocycleH2 G kˣ → MonoidalFiberFunctorIsoClasses k (VecG k G) :=
  Quotient.lift
    (fun J => @Quotient.mk _ (monoidalFiberFunctorSetoid k (VecG k G))
      (cocycleToFiberFunctor k G J))
    (fun J₁ J₂ h => Quotient.sound
      ((cocycleToFiberFunctor_iso_iff_cohomologous k G J₁ J₂).mpr h))

end Prop_1_36_5
