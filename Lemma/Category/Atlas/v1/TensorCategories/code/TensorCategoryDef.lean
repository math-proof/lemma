module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Simple
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Abbrev.v1.Atlas.TensorCategories.code.TensorCategoryDef
public import Def.v1.Atlas.TensorCategories.code.TensorExact.Part3
public import Class.TensorCategories.MultitensorCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear.RigidCategory
public import Class.TensorCategories.TensorCategory.Type.Field.Type.Category.Preadditive.Linear.Abelian.MonoidalCategory.MonoidalPreadditive.MonoidalLinear.RigidCategory
public import Abbrev.TensorCategories.Prop.Type.Type.Definition_1_13_3_MultiringCategory
public import Abbrev.TensorCategories.Prop.Type.Type.Definition_1_13_3_RingCategory
public import Abbrev.TensorCategories.Prop.Type.Type.def_1_13_3_multiring_category
public import Abbrev.TensorCategories.Prop.Type.Type.def_1_13_3_ring_category
public import Class.TensorCategories.IsSemisimpleCategory.Type.Category.Preadditive.HasZeroMorphisms
public import Class.TensorCategories.HasFinitelyManySimples.Type.Category.HasZeroMorphisms
public import Abbrev.TensorCategories.Prop.Type.Type
public import Abbrev.Prop.Type.Type
open CategoryTheory MonoidalCategory Limits TensorCategories
public section


/--
[schur_hom_eq_zero_of_not_iso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/TensorCategoryDef.lean)
-/
@[path]
private lemma main
  [Field k]
  [IsAlgClosed k]
  {C : Type u}
  [Category.{v} C]
  [Preadditive C]
  [Linear k C]
  [Abelian C]
  [LocallyFiniteCategory k C]
  {X Y : C}
  [Simple X]
  [Simple Y]
-- given
  (h : (X ≅ Y) → False) :
-- imply
  ∀ (f : X ⟶ Y), f = 0 := by
-- proof
  intro f
  have := subsingleton_of_forall_eq (0 : X ⟶ Y) fun g => by
    have p := not_congr (isIso_iff_nonzero g)
    simp only [Classical.not_not, Ne] at p
    exact p.mp fun _ => h (asIso g)
  exact Subsingleton.elim f 0


-- created on 2026-10-23
-- updated on 2026-11-30
