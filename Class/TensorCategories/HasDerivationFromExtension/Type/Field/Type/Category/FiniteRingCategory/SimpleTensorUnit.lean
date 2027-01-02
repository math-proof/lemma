module
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Abbrev.v1.Atlas.TensorCategories.code.QuasiBialgebra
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
public import Mathlib.Data.Real.Basic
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
public import Theorem.v1.Atlas.TensorCategories.code.UnitSemisimplicity
public import Instance.v1.Atlas.TensorCategories.code.HigherDerivation
public import Instance.v1.Atlas.TensorCategories.code.Ext1UnitVanishing
@[expose] public section
open CategoryTheory MonoidalCategory Category Limits


namespace TensorCategories

universe v u w
variable {C : Type u} [Category.{v} C] [Abelian C]
section
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [FiniteRingCategory k C]
/-- Existence hypothesis: from a non-split extension of `𝟙_ C` by `𝟙_ C` one can build a
higher derivation system on some finite-dimensional `k`-algebra with nonzero first
coefficient `χ 1`. -/
class HasDerivationFromExtension (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [FiniteRingCategory k C] [Simple (𝟙_ C)] : Prop where
  higher_derivation_from_nonsplit_ext :
    ∀ (V : C) (f : 𝟙_ C ⟶ V) (g : V ⟶ 𝟙_ C) (hfg : f ≫ g = 0),
      (ShortComplex.mk f g hfg).ShortExact →
      ¬ Nonempty (ShortComplex.mk f g hfg).Splitting →
      ∃ (A : Type w) (_ : Ring A) (_ : Algebra k A) (_ : FiniteDimensional k A)
        (ε : A →ₐ[k] k) (hds : HigherDerivationSystem k A ε),
        hds.χ 1 ≠ 0
end

end TensorCategories
