/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/QuasiTensorFunctorProjective.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Preadditive.Schur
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
public import Theorem.Category.Atlas.v1.TensorCategories.code.FiniteTensorCategory
public import Theorem.Category.Atlas.v1.TensorCategories.code.ExactModuleCategory
public import Def.v1.Atlas.TensorCategories.code.ExactModuleCategory.Part4
public import Class.v1.Atlas.TensorCategories.code.QuasiTensorFunctorProjective
@[expose] public section

set_option maxHeartbeats 800000

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u v₁ u₁ w


namespace CategoryTheory

/-- In a rigid abelian monoidal category whose unit object is injective, every
projective object is injective. -/
noncomputable instance projectiveIsInjective_of_rigid
    (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Abelian C]
    [Injective (𝟙_ C)] :
    ProjectiveIsInjective C where
  injective_of_projective P _ := by
    exact Injective.mk (fun {A B : C} (f : A ⟶ P) (m : A ⟶ B) => by
      intro

      haveI : Mono (Pᘁ ◁ m) := by
        have adj := tensorLeftAdjunction (Pᘁ) ((Pᘁ)ᘁ)
        haveI := adj.rightAdjoint_preservesLimits
        haveI : (tensorLeft (Pᘁ)).PreservesMonomorphisms :=
          preservesMonomorphisms_of_preservesLimitsOfShape _
        exact (tensorLeft (Pᘁ)).map_mono m

      set f' : Pᘁ ⊗ A ⟶ 𝟙_ C :=
        (tensorLeftHomEquiv A P (Pᘁ) (𝟙_ C)).symm (f ≫ (ρ_ P).inv)

      obtain ⟨g', hg'⟩ := Injective.factors f' (Pᘁ ◁ m)

      refine ⟨(tensorLeftHomEquiv B P (Pᘁ) (𝟙_ C)) g' ≫ (ρ_ P).hom, ?_⟩
      rw [← cancel_mono (ρ_ P).inv]
      apply (tensorLeftHomEquiv A P (Pᘁ) (𝟙_ C)).symm.injective
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [tensorLeftHomEquiv_symm_naturality]
      simp only [Equiv.symm_apply_apply]
      exact hg')

/-- Any category satisfying `ProjectiveIsInjective` automatically satisfies the
mathlib `HasProjectiveImpliesInjective` typeclass. -/
noncomputable instance (priority := 100) hasProjectiveImpliesInjective_of_rigid
    (C : Type u) [Category.{v} C] [ProjectiveIsInjective C] :
    HasProjectiveImpliesInjective C where
  injective_of_projective P := ProjectiveIsInjective.injective_of_projective P inferInstance

/-- In a rigid abelian monoidal category whose unit object is projective, every
injective object is projective. -/
noncomputable def injectiveIsProjective_of_rigid
    (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Abelian C]
    [Projective (𝟙_ C)] :
    ∀ (I : C), Injective I → Projective I := by
  intro I _
  exact Projective.mk (fun {A B : C} (f : I ⟶ B) (e : A ⟶ B) => by
    intro

    haveI : Epi (e ▷ (Iᘁ : C)) := by
      have adj := tensorRightAdjunction (Iᘁ : C) ((Iᘁ : C)ᘁ)
      haveI := adj.leftAdjoint_preservesColimits
      haveI : (tensorRight (Iᘁ : C)).PreservesEpimorphisms :=
        preservesEpimorphisms_of_preservesColimitsOfShape _
      exact (tensorRight (Iᘁ : C)).map_epi e

    set f' : 𝟙_ C ⟶ B ⊗ (Iᘁ : C) :=
      (tensorRightHomEquiv (𝟙_ C) I (Iᘁ : C) B) ((λ_ I).hom ≫ f)

    obtain ⟨g', hg'⟩ := Projective.factors f' (e ▷ (Iᘁ : C))

    refine ⟨(λ_ I).inv ≫ (tensorRightHomEquiv (𝟙_ C) I (Iᘁ : C) A).symm g', ?_⟩
    rw [Category.assoc, ← cancel_epi (λ_ I).hom,
        ← Category.assoc (λ_ I).hom, Iso.hom_inv_id, Category.id_comp]
    apply (tensorRightHomEquiv (𝟙_ C) I (Iᘁ : C) B).injective
    rw [tensorRightHomEquiv_naturality]
    simp only [Equiv.apply_symm_apply]
    exact hg')

/-- A rigid abelian monoidal category whose unit is both projective and injective
satisfies the quasi-Frobenius property: projectives coincide with injectives. -/
noncomputable instance quasiFrobeniusProperty_of_rigid
    (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Abelian C]
    [Injective (𝟙_ C)] [Projective (𝟙_ C)] :
    ExactModuleCategory.QuasiFrobeniusProperty C where
  projective_is_injective X _ :=
    (projectiveIsInjective_of_rigid C).injective_of_projective X inferInstance
  injective_is_projective X _ :=
    injectiveIsProjective_of_rigid C X inferInstance

end CategoryTheory
