module
public import Mathlib.CategoryTheory.Monoidal.Category
public import Structure.v1.Atlas.TensorCategories.code.ModuleCategory.Part2
public import Abbrev.CategoryTheory.TypeMax.Definition_2_2_1
public import Def.v1.Atlas.TensorCategories.code.ExactModuleCategory.Part4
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
public import Structure.v1.Atlas.TensorCategories.code.ConcreteModuleCategories
@[expose] public section


namespace CategoryTheory

universe v₁ v₂ v₃ vₘ w u₁ u₂ u₃ uₘ
open Category MonoidalCategory LeftModCat
/-- Definition 2.5.4 (EGNO): a `(C, D)`-bimodule category over a field `k`, where `C` and `D`
are multitensor categories. The data consists of compatible left and right actions on `M`
together with pentagon, triangle, and middle-interchange coherence axioms. -/
class Definition_2_5_4_BimoduleCategory
    (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [TensorCategories.MultitensorCategory k C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [Abelian D]
    [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
    [RigidCategory D] [TensorCategories.MultitensorCategory k D]
    (M : Type*) [Category M]
    extends BimoduleCategoryStruct C D M where
  leftPentagon : ∀ (X Y Z : C) (N : M),
    (lactWhiskerRight (α_ X Y Z).hom N) ≫
    (lactAssociator X (Y ⊗ Z) N).hom ≫
    (lactWhiskerLeft X (lactAssociator Y Z N).hom) =
    (lactAssociator (X ⊗ Y) Z N).hom ≫
    (lactAssociator X Y (lactObj Z N)).hom
  leftTriangle : ∀ (X : C) (N : M),
    (lactAssociator X (𝟙_ C) N).hom ≫
    (lactWhiskerLeft X (lactLeftUnitor N).hom) =
    (lactWhiskerRight (ρ_ X).hom N)
  rightPentagon : ∀ (N : M) (X Y Z : D),
    (ractWhiskerLeft (ractAssociator N X Y).hom Z) ≫
    (ractAssociator N (X ⊗ Y) Z).hom ≫
    (ractWhiskerRight N (α_ X Y Z).hom) =
    (ractAssociator (ractObj N X) Y Z).hom ≫
    (ractAssociator N X (Y ⊗ Z)).hom
  rightTriangle : ∀ (N : M) (Y : D),
    (ractAssociator N (𝟙_ D) Y).hom ≫
    (ractWhiskerRight N (λ_ Y).hom) =
    (ractWhiskerLeft (ractRightUnitor N).hom Y)
  leftMiddlePentagon : ∀ (X Y : C) (N : M) (Z : D),
    (ractWhiskerLeft (lactAssociator X Y N).hom Z) ≫
    (middleInterchange X (lactObj Y N) Z).hom ≫
    (lactWhiskerLeft X (middleInterchange Y N Z).hom) =
    (middleInterchange (X ⊗ Y) N Z).hom ≫
    (lactAssociator X Y (ractObj N Z)).hom
  rightMiddlePentagon : ∀ (X : C) (N : M) (Y Z : D),
    (ractWhiskerLeft (middleInterchange X N Y).hom Z) ≫
    (middleInterchange X (ractObj N Y) Z).hom ≫
    (lactWhiskerLeft X (ractAssociator N Y Z).hom) =
    (ractAssociator (lactObj X N) Y Z).hom ≫
    (middleInterchange X N (Y ⊗ Z)).hom

end CategoryTheory
