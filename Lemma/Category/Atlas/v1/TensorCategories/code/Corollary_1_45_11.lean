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
import Mathlib.Data.Real.Basic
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
import Abbrev.v1.Atlas.TensorCategories.code.QuasiTensorFunctor.Part5
import Theorem.v1.Atlas.TensorCategories.code.SimpleObjectHelpers
import Abbrev.v1.Atlas.TensorCategories.code.RegularObject.Part2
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
open CategoryTheory MonoidalCategory


namespace TensorCategories

/--
[fpDimFunction_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Corollary_1_45_11.lean)
-/
@[path]
lemma fpDimFunction_unique
  {C : Type u}
  [Category.{v} C]
  [MonoidalCategory C]
  [hGR : HasGrothendieckFusionRing C]
-- given
  (d₁ d₂ : FPdimFunction (C := C)) :
-- imply
  ∀ (X : C), d₁.fpDim X = d₂.fpDim X := by
-- proof
  letI := hGR.ι_decidableEq
  letI := hGR.ι_fintype
  letI := hGR.ι_nonempty
  letI := hGR.ι_hasPF
  obtain ⟨fpd⟩ := hGR.fusionRing.exists_FPdimData
  intro X
  rw [hGR.fpDimFunction_eq fpd d₁ X, hGR.fpDimFunction_eq fpd d₂ X]

end TensorCategories

namespace TensorCategories

/--
[corollary_1_45_11](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Corollary_1_45_11.lean)
-/
@[path]
lemma corollary_1_45_11
  {k : Type w}
  [Field k]
  {C : Type u}
  [Category.{v} C]
  [MonoidalCategory C]
  [Abelian C]
  [RigidCategory C]
  {D : Type u₁}
  [Category.{v₁} D]
  [MonoidalCategory D]
  [Abelian D]
  [RigidCategory D]
  [hC : HasGrothendieckFusionRing C]
  [hD : HasGrothendieckFusionRing D]
  {QTF : QuasiTensorFunctor k C D}
-- given
  (dC : FPdimFunction (C := C))
  (dD : FPdimFunction (C := D)) :
-- imply
  ∀ (X : C), dD.fpDim (QTF.F.obj X) = dC.fpDim X := by
-- proof
  let dComp : FPdimFunction (C := C) :=
  { fpDim := fun X => dD.fpDim (QTF.F.obj X)
    fpDim_unit := by
      have hiso : Nonempty (QTF.F.obj (𝟙_ C) ≅ 𝟙_ D) := ⟨QTF.unitIso⟩
      rw [dD.fpDim_iso _ _ hiso, dD.fpDim_unit]
    fpDim_pos := fun X => dD.fpDim_pos (QTF.F.obj X)
    fpDim_tensor := fun X Y => by
      have hiso : Nonempty (QTF.F.obj (X ⊗ Y) ≅ QTF.F.obj X ⊗ QTF.F.obj Y) :=
        ⟨(QTF.J X Y).symm⟩
      rw [dD.fpDim_iso _ _ hiso, dD.fpDim_tensor]
    fpDim_iso := fun X Y hXY => by
      have hFiso : Nonempty (QTF.F.obj X ≅ QTF.F.obj Y) :=
        hXY.map (fun e => QTF.F.mapIso e)
      exact dD.fpDim_iso _ _ hFiso }
  intro X
  exact fpDimFunction_unique dComp dC X

end TensorCategories


-- created on 2026-10-23
