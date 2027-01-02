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
public import Abbrev.HasRegularObject.Type
public import Def.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part5
public import Def.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part6
public import Def.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part7
public import Theorem.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part3
public import Theorem.v1.Atlas.TensorCategories.code.FiniteTensorCategory.Part4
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

public section

open CategoryTheory Limits
open MonoidalCategory
open scoped TensorProduct
open TensorCategories



/--
[FiniteTensorCategory.enough_projectives](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean)
-/
@[path]
private lemma enough_projectives
  {k : Type w}
  [Field k]
  {C : Type u}
  [Category.{v} C]
  [FiniteTensorCategory k C] :
-- imply
  EnoughProjectives C :=
-- proof
  FiniteTensorCategory.enoughProj k



/--
[FiniteTensorCategory.hom_finite_dimensional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean)
-/
@[path]
private lemma hom_finite_dimensional
  {k : Type w}
  [Field k]
  {C : Type u}
  [Category.{v} C]
  [FiniteTensorCategory k C]
  {X Y : C} :
-- imply
  FiniteDimensional k (X ⟶ Y) :=
-- proof
  FiniteTensorCategory.homFiniteDim X Y



/--
[Simple.indecomposable'](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean)
-/
@[path]
private lemma indecomposable'
  {C : Type u}
  [Category.{v} C]
  [Abelian C]
  {X : C}
  [Simple X] :
-- imply
  Indecomposable X :=
-- proof
  indecomposable_of_simple X



/--
[projective_cover_simple_indecomposable](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean)
-/
@[path]
private lemma projective_cover_simple_indecomposable
  {C : Type u}
  [Category.{v} C]
  [Abelian C]
  [EnoughProjectives C]
  [HasProjectiveCoversOfSimples C]
  {X : C}
  [Simple X] :
-- imply
  Indecomposable (exists_projective_cover_of_simple X).1 := by
-- proof
  set cover := exists_projective_cover_of_simple X
  set P := cover.1
  set pc := cover.2
  set π := pc.π
  haveI : Projective P := pc.proj
  haveI : Epi π := pc.epi_π
  refine ⟨?_, ?_⟩
  ·
    exact fun hP => (indecomposable_of_simple X).1 (IsZero.of_epi π hP)
  ·
    intro A B φ
    set gA : A ⟶ X := biprod.inl ≫ φ.inv ≫ π
    set gB : B ⟶ X := biprod.inr ≫ φ.inv ≫ π
    have aux_B_zero : Epi gA → IsZero B := by
      intro _
      obtain ⟨s, hs⟩ := Projective.factors π gA
      set f : P ⟶ P := s ≫ biprod.inl ≫ φ.inv
      have hfπ : f ≫ π = π := by simp only [f, Category.assoc]; exact hs
      haveI := pc.minimal f hfπ
      have key : (f ≫ φ.hom) ≫ biprod.snd = 0 := by
        simp only [f, Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_snd, comp_zero]
      haveI : IsIso (f ≫ φ.hom) := inferInstance
      have hsnd : (biprod.snd : A ⊞ B ⟶ B) = 0 := by
        rw [show (biprod.snd : A ⊞ B ⟶ B) = 𝟙 _ ≫ biprod.snd from (Category.id_comp _).symm,
          show 𝟙 (A ⊞ B) = inv (f ≫ φ.hom) ≫ (f ≫ φ.hom) from (IsIso.inv_hom_id _).symm,
          Category.assoc, key, comp_zero]
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 B = biprod.inr ≫ biprod.snd := biprod.inr_snd.symm
        _ = biprod.inr ≫ 0 := by rw [hsnd]
        _ = 0 := comp_zero
    have aux_A_zero : Epi gB → IsZero A := by
      intro _
      obtain ⟨s, hs⟩ := Projective.factors π gB
      set f : P ⟶ P := s ≫ biprod.inr ≫ φ.inv
      have hfπ : f ≫ π = π := by simp only [f, Category.assoc]; exact hs
      haveI := pc.minimal f hfπ
      have key : (f ≫ φ.hom) ≫ biprod.fst = 0 := by
        simp only [f, Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_fst, comp_zero]
      haveI : IsIso (f ≫ φ.hom) := inferInstance
      have hfst : (biprod.fst : A ⊞ B ⟶ A) = 0 := by
        rw [show (biprod.fst : A ⊞ B ⟶ A) = 𝟙 _ ≫ biprod.fst from (Category.id_comp _).symm,
          show 𝟙 (A ⊞ B) = inv (f ≫ φ.hom) ≫ (f ≫ φ.hom) from (IsIso.inv_hom_id _).symm,
          Category.assoc, key, comp_zero]
      rw [IsZero.iff_id_eq_zero]
      calc 𝟙 A = biprod.inl ≫ biprod.fst := biprod.inl_fst.symm
        _ = biprod.inl ≫ 0 := by rw [hfst]
        _ = 0 := comp_zero
    by_cases hgA : gA = 0
    · have hgB : gB ≠ 0 := by
        intro hgB0
        have h0 : φ.inv ≫ π = 0 := by
          apply biprod.hom_ext'
          · simp [show biprod.inl ≫ (φ.inv ≫ π) = gA from by simp [gA], hgA]
          · simp [show biprod.inr ≫ (φ.inv ≫ π) = gB from by simp [gB], hgB0]
        exact (indecomposable_of_simple X).1
          (IsZero.of_epi_eq_zero π
            (by rw [show π = φ.hom ≫ (φ.inv ≫ π) from by simp, h0, comp_zero]))
      left; exact aux_A_zero (epi_of_nonzero_to_simple hgB)
    · right; exact aux_B_zero (epi_of_nonzero_to_simple hgA)



/--
[nonzero_of_epi_to_simple](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean)
-/
@[path]
private lemma nonzero_of_epi_to_simple
  {C : Type u}
  [Category.{v} C]
  [Abelian C]
  {X Y : C}
  [Simple Y]
  {f : X ⟶ Y}
  [Epi f] :
-- imply
  f ≠ 0 := by
-- proof
  intro hf
  exact id_nonzero Y ((cancel_epi f).mp (by rw [hf]; simp))



/--
[HasRegularObject.regularObj_coeff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean)
-/
@[path]
private lemma regularObj_coeff
  {C : Type u}
  [Category.{v} C]
  [MonoidalCategory C]
  [h : HasRegularObject C]
  {i : h.ι} :
-- imply
  h.regularObj.coeff i = h.fpData.fpDimSimple i := by
-- proof
  exact FiniteTensorCategoryFPData.regularObject_coeff (D := h.fpData) (i := i)



/--
[HasRegularObject.regularCoeff_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean)
-/
@[path]
private lemma regularCoeff_pos
  {C : Type u}
  [Category.{v} C]
  [MonoidalCategory C]
  [h : HasRegularObject C]
  {i : h.ι} :
-- imply
  h.regularCoeff i > 0 := by
-- proof
  simpa [HasRegularObject.regularCoeff, HasRegularObject.regularObj] using
    FiniteTensorCategoryFPData.regularObject_coeff (D := h.fpData) (i := i) ▸
      h.fpData.fpDimSimple_pos i



/--
[fpdimCat_ge_fpdimProjUnit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean)
-/
@[path]
private lemma fpdimCat_ge_fpdimProjUnit
  {C : Type u}
  [Category.{v} C]
  [MonoidalCategory C]
  [Abelian C]
  [EnoughProjectives C]
  [HasCategoricalFPdim C]
  [h : HasFPdimInequality C] :
-- imply
  HasCategoricalFPdim.fpdimCat (C := C) > h.fpdimProjUnit := by
-- proof
  have hN : (↑h.numSimples : ℝ) ≥ 1 := by exact_mod_cast h.numSimples_pos
  calc HasCategoricalFPdim.fpdimCat (C := C)
    > ↑h.numSimples * h.fpdimProjUnit :=
      h.fpdim_gt_numSimples_mul_fpdimProjUnit
    _ ≥ 1 * h.fpdimProjUnit := by
      apply mul_le_mul_of_nonneg_right hN (le_of_lt h.fpdimProjUnit_pos)
    _ = h.fpdimProjUnit := one_mul _


/--
[endo_isIso_of_comp_epi_eq_of_localEnd](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean)
-/
@[path]
private lemma endo_isIso_of_comp_epi_eq_of_localEnd_eq
  {C : Type u}
  [Category.{v} C]
  [Abelian C]
  {P X : C}
  [Projective P]
  [Simple X]
  [IsLocalRing (End P)]
  {π : P ⟶ X}
  [Epi π]
  {f : End P}
-- given
  (hf : f.asHom ≫ π = π) :
-- imply
  IsIso f.asHom := by
-- proof
  exact CategoryTheory.endo_isIso_of_comp_epi_eq_of_localEnd π f hf

/--
[HasRegularObject.fpDimProjCover_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean)
-/
@[path]
private lemma fpDimProjCover_pos_eq
  {C : Type u}
  [Category.{v} C]
  [MonoidalCategory C]
  [h : HasRegularObject C]
  {i : h.ι} :
-- imply
  h.fpDimProjCover i > 0 := by
-- proof
  exact h.fpData.fpDimProjCover_pos i

/--
[HasRegularObject.fpdimRegular_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean)
-/
@[path]
private lemma fpdimRegular_eq_eq
  {C : Type u}
  [Category.{v} C]
  [MonoidalCategory C]
  [h : HasRegularObject C] :
-- imply
  HasRegularObject.fpdimRegular (C := C) = ∑ i : h.ι, h.regularCoeff i * h.fpDimProjCover i := by
-- proof
  exact CategoryTheory.HasRegularObject.fpdimRegular_eq

/--
[HasRegularObject.fpdimRegular_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean)
-/
@[path]
private lemma fpdimRegular_pos_eq
  {C : Type u}
  [Category.{v} C]
  [MonoidalCategory C]
  [h : HasRegularObject C] :
-- imply
  HasRegularObject.fpdimRegular (C := C) > 0 := by
-- proof
  apply CategoryTheory.HasRegularObject.fpdimRegular_pos

/--
[fpdimRegular_ne_zero_of_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/FiniteTensorCategory.lean)
-/
@[path]
private lemma fpdimRegular_ne_zero_of_pos_eq
  {C : Type u}
  [Category.{v} C]
  [MonoidalCategory C]
  [HasRegularObject C] :
-- imply
  HasRegularObject.fpdimRegular (C := C) ≠ 0 := by
-- proof
  apply CategoryTheory.fpdimRegular_ne_zero_of_pos


-- created on 2026-10-23
end
