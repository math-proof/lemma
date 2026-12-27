module
public import Initialize.Tactic.Attr.Basic
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Free.Coherence
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.End
public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.RingTheory.Finiteness.Basic
public import Def.v1.Atlas.TensorCategories.code.BasicMonoidalDefs.Part6
public import Abbrev.TypeMax_Add_1
public import Abbrev.MonoidalCategoryMonoidalOpposite.Type
open CategoryTheory MonoidalCategory Category TensorCategories


/--
[prop_1_2_2_left](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/BasicMonoidalDefs.lean)
-/
@[path]
private lemma prop_1_2_2_left_aux
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {X Y : C} :
-- imply
  (α_ (𝟙_ C) X Y).hom ≫ (λ_ (X ⊗ Y)).hom = (λ_ X).hom ▷ Y := by
-- proof
  rw [leftUnitor_tensor_hom, Iso.hom_inv_id_assoc]

/--
[unitors_inv_equal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/BasicMonoidalDefs.lean)
-/
@[path]
private lemma unitors_inv_equal_aux
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] :
-- imply
  (λ_ (𝟙_ C : C)).inv = (ρ_ (𝟙_ C : C)).inv := by
-- proof
  rw [← cancel_mono (λ_ (𝟙_ C : C)).hom, Iso.inv_hom_id, unitors_equal, Iso.inv_hom_id]

/--
[rightUnitor_conjugate_whiskerRight_unit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/BasicMonoidalDefs.lean)
-/
@[path]
private lemma rightUnitor_conjugate_whiskerRight_unit_aux
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
-- given
  (h : (𝟙_ C : C) ⟶ 𝟙_ C) :
-- imply
  h ▷ 𝟙_ C = (ρ_ (𝟙_ C)).hom ≫ h ≫ (ρ_ (𝟙_ C)).inv := by
-- proof
  have nat := rightUnitor_naturality h
  calc
    _ = h ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).inv := by simp
    _ = (ρ_ (𝟙_ C)).hom ≫ h ≫ (ρ_ (𝟙_ C)).inv := by rw [← assoc, nat, assoc]

/--
[rightUnitor_conjugate_whiskerLeft_unit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/BasicMonoidalDefs.lean)
-/
@[path]
private lemma rightUnitor_conjugate_whiskerLeft_unit_aux
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
-- given
  (h : (𝟙_ C : C) ⟶ 𝟙_ C) :
-- imply
  𝟙_ C ◁ h = (ρ_ (𝟙_ C)).hom ≫ h ≫ (ρ_ (𝟙_ C)).inv := by
-- proof
  have nat := leftUnitor_naturality h
  calc
    _ = 𝟙_ C ◁ h ≫ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv := by simp
    _ = (λ_ (𝟙_ C)).hom ≫ h ≫ (λ_ (𝟙_ C)).inv := by rw [← assoc, nat, assoc]
    _ = (ρ_ (𝟙_ C)).hom ≫ h ≫ (ρ_ (𝟙_ C)).inv := by rw [unitors_equal, unitors_inv_equal]

/--
[prop_1_2_7](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/BasicMonoidalDefs.lean)
-/
@[path]
private lemma prop_1_2_7_aux
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {f g : (𝟙_ C : C) ⟶ 𝟙_ C} :
-- imply
  f ≫ g = g ≫ f := by
-- proof
  have expand1 : f ⊗ₘ g = (ρ_ (𝟙_ C)).hom ≫ (f ≫ g) ≫ (ρ_ (𝟙_ C)).inv := by
    rw [MonoidalCategory.tensorHom_def,
      rightUnitor_conjugate_whiskerRight_unit_aux f,
      rightUnitor_conjugate_whiskerLeft_unit_aux g]; simp [assoc]
  have expand2 : f ⊗ₘ g = (ρ_ (𝟙_ C)).hom ≫ (g ≫ f) ≫ (ρ_ (𝟙_ C)).inv := by
    rw [tensorHom_def',
      rightUnitor_conjugate_whiskerLeft_unit_aux g,
      rightUnitor_conjugate_whiskerRight_unit_aux f]; simp [assoc]
  have := expand1.symm.trans expand2
  simp [cancel_epi] at this
  exact this

/--
[Proposition_1_2_7](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/BasicMonoidalDefs.lean)
-/
@[path]
private lemma main
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {f g : (𝟙_ C : C) ⟶ 𝟙_ C} :
-- imply
  f ≫ g = g ≫ f :=
-- proof
  prop_1_2_7_aux


-- created on 2026-10-23
