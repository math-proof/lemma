module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Submodule
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Products.Basic
public import Abbrev.TypeMax.Type.Type
public import Def.v1.Atlas.TensorCategories.code.CoalgebraBialgebra
public import Def.v1.Atlas.TensorCategories.code.CoalgebraBialgebra.Part2
open Coalgebra CategoryTheory MonoidalCategory
open scoped TensorProduct


/--
[unit_endo_comp_eval](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/CoalgebraBialgebra.lean)
-/
@[path]
private lemma main
  {k : Type u} [CommRing k]
  {C : Type v} [Category.{w} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {F : C ⥤ ModuleCat.{u} k} [F.Monoidal] [F.Faithful]
  {f g : 𝟙_ (ModuleCat.{u} k) ⟶ 𝟙_ (ModuleCat.{u} k)} :
-- imply
  (f ≫ g).hom (1 : k) = f.hom (1 : k) * g.hom (1 : k) := by
-- proof
  show g.hom (f.hom 1) = f.hom 1 * g.hom 1
  have := g.hom.map_smul (f.hom 1) (1 : k)
  simp only [smul_eq_mul, mul_one] at this
  exact this

/--
[Coalgebra.exists_fg_submodule_comul_mem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/CoalgebraBialgebra.lean)
-/
@[path]
private lemma exists_fg_submodule_comul_mem_eq
  {R : Type u} [CommRing R]
  {C : Type v} [AddCommGroup C] [Module R C] [Coalgebra R C]
  {c : C} :
-- imply
  ∃ V : Submodule R C, V.FG ∧ c ∈ V ∧ Coalgebra.comul c ∈ Submodule.map₂ (TensorProduct.mk R C C) ⊤ V := by
-- proof
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset (R := R) (Coalgebra.comul c)
  let V := Submodule.span R (Finset.image Prod.snd S : Set C)
  refine ⟨V, ?_, ?_, ?_⟩
  ·
    exact Submodule.fg_span (Finset.image Prod.snd S).finite_toSet
  ·
    have hcounit := Coalgebra.rTensor_counit_comul (R := R) c
    rw [hS] at hcounit
    simp only [map_sum, LinearMap.rTensor_tmul] at hcounit
    have hc : c = ∑ p ∈ S, Coalgebra.counit (R := R) p.1 • p.2 := by
      have := congr_arg (TensorProduct.lid R C) hcounit
      simp only [map_sum, TensorProduct.lid_tmul, one_smul] at this
      exact this.symm
    rw [hc]
    apply Submodule.sum_mem
    intro p hp
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hp))
  ·
    rw [hS]
    apply Submodule.sum_mem
    intro p hp
    exact Submodule.apply_mem_map₂ _ Submodule.mem_top
      (Submodule.subset_span (Finset.mem_image_of_mem _ hp))

/--
[endF_tensor_hom_tmul](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/CoalgebraBialgebra.lean)
-/
@[path]
private lemma endF_tensor_hom_tmul
  {k : Type u} [CommRing k]
  {C : Type v} [Category.{w} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {F : C ⥤ ModuleCat.{u} k} [F.Monoidal] [F.Faithful]
  {X Y : C}
  {η₁ η₂ : End F} :
-- imply
  endF_tensor_hom k C F X Y (η₁ ⊗ₜ[k] η₂) =
    End.of (η₁.asHom.app X ⊗ₘ η₂.asHom.app Y) := by
-- proof
  simp only [endF_tensor_hom, LinearMap.comp_apply, TensorProduct.map_tmul,
    evalAtHom, wrapEnd, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

/--
[endF_counit_one_proof](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/CoalgebraBialgebra.lean)
-/
@[path]
private lemma endF_counit_one_proof
  {k : Type u} [CommRing k]
  {C : Type v} [Category.{w} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {F : C ⥤ ModuleCat.{u} k} [F.Monoidal] [F.Faithful] :
-- imply
  endF_counit_def k C F 1 = 1 := by
-- proof
  show ((Functor.Monoidal.εIso F).hom ≫ (1 : End F).asHom.app (𝟙_ C) ≫
    (Functor.Monoidal.εIso F).inv).hom (1 : k) = 1
  rw [show (1 : End F).asHom.app (𝟙_ C) = 𝟙 (F.obj (𝟙_ C)) from rfl]
  rw [Category.id_comp, Iso.hom_inv_id]
  rfl

/--
[endF_mul_compr₂_counit_proof](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/CoalgebraBialgebra.lean)
-/
@[path]
private lemma endF_mul_compr₂_counit_proof
  {k : Type u} [CommRing k]
  {C : Type v} [Category.{w} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {F : C ⥤ ModuleCat.{u} k} [F.Monoidal] [F.Faithful] :
-- imply
  (LinearMap.mul k (End F)).compr₂ (endF_counit_def k C F) =
    (LinearMap.mul k k).compl₁₂ (endF_counit_def k C F) (endF_counit_def k C F) := by
-- proof
  ext η ν
  simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', endF_counit_def,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compl₁₂_apply]
  have hmul : (η * ν).asHom.app (𝟙_ C) = ν.asHom.app (𝟙_ C) ≫ η.asHom.app (𝟙_ C) := rfl
  rw [hmul]
  have h_reassoc : (Functor.Monoidal.εIso F).hom ≫
    (ν.asHom.app (𝟙_ C) ≫ η.asHom.app (𝟙_ C)) ≫ (Functor.Monoidal.εIso F).inv =
    ((Functor.Monoidal.εIso F).hom ≫ ν.asHom.app (𝟙_ C) ≫ (Functor.Monoidal.εIso F).inv) ≫
    ((Functor.Monoidal.εIso F).hom ≫ η.asHom.app (𝟙_ C) ≫ (Functor.Monoidal.εIso F).inv) := by
    simp only [Category.assoc]; congr 1; congr 1; rw [Iso.inv_hom_id_assoc]
  rw [h_reassoc, main (F := F), mul_comm]

/--
[endF_mul_compr](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/CoalgebraBialgebra.lean)
-/
@[path]
private lemma endF_mul_compr
  {k : Type u} [CommRing k]
  {C : Type v} [Category.{w} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {F : C ⥤ ModuleCat.{u} k} [F.Monoidal] [F.Faithful] :
-- imply
  (LinearMap.mul k (End F)).compr₂ (endF_counit_def k C F) =
    (LinearMap.mul k k).compl₁₂ (endF_counit_def k C F) (endF_counit_def k C F) :=
-- proof
  endF_mul_compr₂_counit_proof (F := F)


-- created on 2026-10-23
-- updated on 2026-12-06
