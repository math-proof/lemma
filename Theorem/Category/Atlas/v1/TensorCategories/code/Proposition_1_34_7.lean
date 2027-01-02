module
import Lemma.Category.Atlas.v1.TensorCategories.code.Proposition_1_34_7

public import Mathlib
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Structure.v1.Atlas.TensorCategories.code.QuasiTensorFunctor.Part3
public import Lemma.Category.Atlas.v1.TensorCategories.code.QuasiTensorFunctor

public section

open CategoryTheory MonoidalCategory


/--
[Proposition_1_34_7](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_34_7.lean)
-/
public theorem Proposition_1_34_7
  {k : Type w}
  [Field k]
  {C : Type u}
  [Category.{v} C]
  [Preadditive C]
  [Linear k C]
  [Abelian C]
  [MonoidalCategory C]
  [MonoidalPreadditive C]
  [MonoidalLinear k C]
  {F₁ F₂ : TensorCategories.QuasiFiberFunctor k C}
-- given
  (hHomFiniteDim : ∀ (X Y : C), FiniteDimensional k (X ⟶ Y)) :
-- imply
  Nonempty (F₁.F ≅ F₂.F) :=
-- proof
  Category.Atlas.v1.TensorCategories.code.Proposition_1_34_7 (F₁ := F₁) (F₂ := F₂) hHomFiniteDim


-- created on 2026-10-23
