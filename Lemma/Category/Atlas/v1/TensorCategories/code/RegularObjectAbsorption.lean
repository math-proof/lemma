import Mathlib
import Initialize.Tactic.Attr.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Abbrev.v1.Atlas.TensorCategories.code.QuasiBialgebra
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.Projective
import Def.v1.Atlas.TensorCategories.code.FrobeniusPerron.Part6
import Theorem.Category.Atlas.v1.TensorCategories.code.FrobeniusPerron
import Lemma.Category.Atlas.v1.TensorCategories.code.QuasiTensorFunctor
import Theorem.Category.Atlas.v1.TensorCategories.code.RegularObject
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Structure.v1.Atlas.TensorCategories.code.QuasiTensorFunctor.Part3
import Theorem.v1.Atlas.TensorCategories.code.SimpleObjectHelpers
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Abbrev.FiniteTensorCategoryFPData.FormalProjectiveSumI
import Def.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part7
import Class.CategoryTheory.FiniteTensorCategory.Type.Field.Type.Category
import Class.CategoryTheory.HasCartanMatrix.Type.Field.Type.Category.Preadditive.Linear.HasJordanHolderMultiplicity
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Def.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part2
import Class.CategoryTheory.HasTensorProjectiveProperty.Type.Category.MonoidalCategory.HasZeroMorphisms
import Instance.HasTensorProjectiveProperty.Type
import Class.CategoryTheory.HasDualProjectiveProperty.Type.Category.MonoidalCategory.HasZeroMorphisms.RigidCategory
import Instance.HasDualProjectiveProperty.Type
import Class.CategoryTheory.HasProjectiveImpliesInjective.Type.Category
import Class.CategoryTheory.HasEnoughInjectivesFromRigid.Type.Category.MonoidalCategory.Abelian.RigidCategory.EnoughProjectives
import Class.CategoryTheory.HasJordanHolderMultiplicity.Type.Field.Type.Category.Preadditive.Linear
import Class.CategoryTheory.HasHomMultiplicityFormula.Type.Field.Type.Category.Preadditive.Linear.EnoughProjectives.HasJordanHolderMultiplicity
import Structure.CategoryTheory.FiniteTensorCategoryData.Type.Fintype.DecidableEq.Nonempty.Function_Real.Function_Real.Function_Function_Nat.All_GtFpDimSimple_0.All_GtFpDimProjCover_0.All_GeCartanEntry.All_EqSum_Mul_FpDimSimple_FpDimProjCover
import Instance.RigidCategory.Vec
import Instance.Projective.Type
import Instance.EnoughProjectives.FGModuleCat
import Instance.FiniteTensorCategory.Type.FGModuleCat
import Lemma.Category.Atlas.v1.TensorCategories.code.FiniteTensorCategory
open Finset CategoryTheory


namespace CategoryTheory.FiniteTensorCategoryData

/--
[absorption_identity_K0_level](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/RegularObjectAbsorption.lean)
-/
lemma absorption_identity_K0_level
  {D : FiniteTensorCategoryData}
  {fpDimZ : ℝ}
  {tensorDecomp : D.ι → D.ι → ℝ}
-- given
  (h_hom_level : ∀ homDim : D.ι → D.ι → ℝ, ∀ j : D.ι, (∑ i : D.ι, D.fpDimSimple i * (∑ k : D.ι, tensorDecomp i k * homDim k j)) = fpDimZ * (∑ i : D.ι, D.fpDimSimple i * homDim i j)) :
-- imply
  ∀ j : D.ι, (∑ i : D.ι, D.fpDimSimple i * tensorDecomp i j) = fpDimZ * D.fpDimSimple j := by
-- proof
  intro j
  have h := h_hom_level (fun k j' => if k = j' then 1 else 0) j
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  exact h

end CategoryTheory.FiniteTensorCategoryData

namespace CategoryTheory.FiniteTensorCategoryData

/--
[absorption_identity_K0_level_right](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/RegularObjectAbsorption.lean)
-/
lemma absorption_identity_K0_level_right
  {D : FiniteTensorCategoryData}
  {fpDimZ : ℝ}
  {tensorDecompRight : D.ι → D.ι → ℝ}
-- given
  (h_hom_level_right : ∀ homDim : D.ι → D.ι → ℝ, ∀ j : D.ι, (∑ i : D.ι, D.fpDimSimple i * (∑ k : D.ι, tensorDecompRight i k * homDim k j)) = fpDimZ * (∑ i : D.ι, D.fpDimSimple i * homDim i j)) :
-- imply
  ∀ j : D.ι, (∑ i : D.ι, D.fpDimSimple i * tensorDecompRight i j) = fpDimZ * D.fpDimSimple j := by
-- proof
  intro j
  have h := h_hom_level_right (fun k j' => if k = j' then 1 else 0) j
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  exact h
/- Absorption identity on the Grothendieck ring: the regular object satisfies the
expected eigenvalue relation with respect to the fusion coefficients. -/

end CategoryTheory.FiniteTensorCategoryData


-- created on 2026-10-23
-- updated on 2027-01-01
