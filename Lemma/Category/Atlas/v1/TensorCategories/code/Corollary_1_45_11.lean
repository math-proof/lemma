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
public import Lemma.Category.Atlas.v1.TensorCategories.code.FiniteTensorCategory
open CategoryTheory MonoidalCategory
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[fpDimFunction_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Corollary_1_45_11.lean)
-/
@[path]
private lemma main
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


/--
[fpDimFunction_unique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Corollary_1_45_11.lean)
-/
public abbrev TensorCategories.fpDimFunction_unique := @_root_.main


/--
[corollary_1_45_11](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Corollary_1_45_11.lean)
-/
@[path]
private lemma corollary_1_45_11_path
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
  {QTF : TensorCategories.QuasiTensorFunctor k C D}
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
  exact main dComp dC X


-- created on 2026-10-23
-- updated on 2027-01-01
