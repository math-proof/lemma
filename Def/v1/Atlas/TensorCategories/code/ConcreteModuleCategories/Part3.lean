/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/ConcreteModuleCategories.lean -/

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
public import Theorem.Category.Atlas.v1.TensorCategories.code.FiniteTensorCategory
public import Theorem.v1.Atlas.TensorCategories.code.DeligneTensorProductMonoidal
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Abbrev.v1.Atlas.TensorCategories.code.QuasiBialgebra
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Module.Projective
public import Def.v1.Atlas.TensorCategories.code.FrobeniusPerron.Part6
public import Theorem.Category.Atlas.v1.TensorCategories.code.FrobeniusPerron
public import Lemma.Category.Atlas.v1.TensorCategories.code.QuasiTensorFunctor
public import Theorem.Category.Atlas.v1.TensorCategories.code.RegularObject
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Structure.v1.Atlas.TensorCategories.code.QuasiTensorFunctor.Part3
public import Theorem.v1.Atlas.TensorCategories.code.SimpleObjectHelpers
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Abbrev.FiniteTensorCategoryFPData.FormalProjectiveSumI
public import Def.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part7
public import Class.CategoryTheory.FiniteTensorCategory.Type.Field.Type.Category
public import Class.CategoryTheory.HasCartanMatrix.Type.Field.Type.Category.Preadditive.Linear.HasJordanHolderMultiplicity
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Def.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part2
public import Class.CategoryTheory.HasTensorProjectiveProperty.Type.Category.MonoidalCategory.HasZeroMorphisms
public import Instance.HasTensorProjectiveProperty.Type
public import Class.CategoryTheory.HasDualProjectiveProperty.Type.Category.MonoidalCategory.HasZeroMorphisms.RigidCategory
public import Instance.HasDualProjectiveProperty.Type
public import Class.CategoryTheory.HasProjectiveImpliesInjective.Type.Category
public import Class.CategoryTheory.HasEnoughInjectivesFromRigid.Type.Category.MonoidalCategory.Abelian.RigidCategory.EnoughProjectives
public import Class.CategoryTheory.HasJordanHolderMultiplicity.Type.Field.Type.Category.Preadditive.Linear
public import Class.CategoryTheory.HasHomMultiplicityFormula.Type.Field.Type.Category.Preadditive.Linear.EnoughProjectives.HasJordanHolderMultiplicity
public import Structure.CategoryTheory.FiniteTensorCategoryData.Type.Fintype.DecidableEq.Nonempty.Function_Real.Function_Real.Function_Function_Nat.All_GtFpDimSimple_0.All_GtFpDimProjCover_0.All_GeCartanEntry.All_EqSum_Mul_FpDimSimple_FpDimProjCover
public import Instance.RigidCategory.Vec
public import Instance.Projective.Type
public import Instance.EnoughProjectives.FGModuleCat
public import Instance.FiniteTensorCategory.Type.FGModuleCat
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Def.v1.Atlas.TensorCategories.code.ConcreteModuleCategories.Part2
public import Instance.BimoduleCategory.Type.Type.Type

@[expose] public section

set_option maxHeartbeats 800000

universe v₁ v₂ v₃ vₘ w u₁ u₂ u₃ uₘ


namespace CategoryTheory

open Category MonoidalCategory LeftModCat

section BimoduleCategory

/-- Any multitensor category `C` is a `(C, C)`-bimodule category over itself in the sense of
Definition 2.5.4, with all coherence axioms following from the monoidal pentagon and triangle. -/
noncomputable def selfBimoduleCategory
    (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [TensorCategories.MultitensorCategory k C] :
    Definition_2_5_4_BimoduleCategory k C C C where
  __ := selfBimoduleCategoryStruct C
  leftPentagon X Y Z N := by
    simp only [selfBimoduleCategoryStruct]
    exact pentagon X Y Z N
  leftTriangle X N := by
    simp only [selfBimoduleCategoryStruct]
    exact triangle X N
  rightPentagon N X Y Z := by
    simp only [selfBimoduleCategoryStruct]
    exact pentagon N X Y Z
  rightTriangle N Y := by
    simp only [selfBimoduleCategoryStruct]
    exact triangle N Y
  leftMiddlePentagon X Y N Z := by
    simp only [selfBimoduleCategoryStruct]
    exact pentagon X Y N Z
  rightMiddlePentagon X N Y Z := by
    simp only [selfBimoduleCategoryStruct]
    exact pentagon X N Y Z

end BimoduleCategory
end CategoryTheory
