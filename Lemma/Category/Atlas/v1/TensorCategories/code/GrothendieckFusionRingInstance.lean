module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Basic.Real.Basic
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
public import Mathlib.CategoryTheory.Monoidal.Functor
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
public import Mathlib.Data.Real.Basic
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
public import Theorem.Category.Atlas.v1.TensorCategories.code.GrothendieckRingCategorical
public import Def.v1.Atlas.TensorCategories.code.GrothendieckRingCategorical.Part4
public import Def.v1.Atlas.TensorCategories.code.GrothendieckFusionRingInstance.Part2
public import Instance.HasPerronFrobeniusProperty.Fin1
public import Theorem.v1.Atlas.TensorCategories.code.GrothendieckFusionRingInstance
open CategoryTheory MonoidalCategory


/--
[jhFpDim_unit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckFusionRingInstance.lean)
-/
@[path]
private lemma jhFpDim_unit_eq
  [Field κ]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear κ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear κ C] [RigidCategory C] [CategoricalFusionData κ C] [HasJordanHolderMultiplicities κ C]
-- given
  (fpd : (CategoricalFusionData.toFusionRing (κ := κ) (C := C)).FPdimData) :
-- imply
  jhFpDim fpd (𝟙_ C) = 1 := by
-- proof
  apply CategoryTheory.jhFpDim_unit fpd

/--
[jhFpDim_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckFusionRingInstance.lean)
-/
@[path]
private lemma jhFpDim_pos_eq
  [Field κ]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear κ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear κ C] [RigidCategory C] [CategoricalFusionData κ C] [HasJordanHolderMultiplicities κ C]
  {X : C}
-- given
  (fpd : (CategoricalFusionData.toFusionRing (κ := κ) (C := C)).FPdimData) :
-- imply
  0 < jhFpDim fpd X := by
-- proof
  apply CategoryTheory.jhFpDim_pos fpd X

/--
[jhFpDim_tensor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckFusionRingInstance.lean)
-/
@[path]
private lemma jhFpDim_tensor_eq
  [Field κ]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear κ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear κ C] [RigidCategory C] [CategoricalFusionData κ C] [HasJordanHolderMultiplicities κ C]
  {X Y : C}
-- given
  (fpd : (CategoricalFusionData.toFusionRing (κ := κ) (C := C)).FPdimData) :
-- imply
  jhFpDim fpd (X ⊗ Y) = jhFpDim fpd X * jhFpDim fpd Y := by
-- proof
  apply CategoryTheory.jhFpDim_tensor fpd X Y

/--
[jhFpDim_iso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GrothendieckFusionRingInstance.lean)
-/
@[path]
private lemma jhFpDim_iso_eq
  [Field κ]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear κ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear κ C] [RigidCategory C] [CategoricalFusionData κ C] [HasJordanHolderMultiplicities κ C]
  {X Y : C}
-- given
  (fpd : (CategoricalFusionData.toFusionRing (κ := κ) (C := C)).FPdimData)
  (h : Nonempty (X ≅ Y)) :
-- imply
  jhFpDim fpd X = jhFpDim fpd Y := by
-- proof
  apply CategoryTheory.jhFpDim_iso fpd X Y h


-- created on 2026-10-23
-- updated on 2027-01-01
