module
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
public import Class.v1.Atlas.TensorCategories.code.GrothendieckRingCategorical
@[expose] public section
open CategoryTheory MonoidalCategory Limits Finset
open TensorCategories


namespace FusionCategoryBridge

universe v u
open CategoricalFusionData
variable {κ : Type*} [Field κ] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear κ C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear κ C]
  [RigidCategory C]
variable [cfd : CategoricalFusionData κ C]
/-- Categorical multitensor data for a `κ`-linear monoidal preadditive category `C`: a finite
set of representatives `S i` of simples together with fusion coefficients `N`, a unit set `I₀`,
involution and the based-ring axioms. Used to model multitensor (not necessarily tensor)
categories. -/
class CategoricalMultitensorData (κ : Type*) [Field κ] (C : Type u) [Category.{v} C]
    [Preadditive C] [Linear κ C]
    [MonoidalCategory C] [MonoidalPreadditive C] where
  ι : Type
  [ι_fintype : Fintype ι]
  [ι_deceq : DecidableEq ι]
  S : ι → C
  S_simple : ∀ i, Simple (S i)
  N : ι → ι → ι → ℕ
  N_eq_finrank : ∀ i j k, N i j k = Module.finrank κ (S k ⟶ (S i ⊗ S j))
  I₀ : Finset ι
  star : ι → ι
  star_star : ∀ i, star (star i) = i
  N_assoc : ∀ i j m l, ∑ p : ι, N i j p * N p m l = ∑ p : ι, N j m p * N i p l
  N_sum_I₀_mul_left : ∀ j k, (∑ p ∈ I₀, N p j k) = if j = k then 1 else 0
  N_sum_I₀_mul_right : ∀ i k, (∑ p ∈ I₀, N i p k) = if i = k then 1 else 0
  N_duality_trace : ∀ i j, (∑ k ∈ I₀, N i j k) = if i = star j then 1 else 0
  N_star_anti : ∀ i j k, N i j k = N (star j) (star i) (star k)

end FusionCategoryBridge
