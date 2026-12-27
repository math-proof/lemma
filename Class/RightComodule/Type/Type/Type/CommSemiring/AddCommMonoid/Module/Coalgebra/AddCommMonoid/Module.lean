module
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Submodule
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Products.Basic
public import Abbrev.v1.Atlas.TensorCategories.code.CoalgebraBialgebra.Part2
public import Instance.Comodule.Type.Type.Type
@[expose] public section
open scoped TensorProduct
open Coalgebra CategoryTheory


class RightComodule (R : Type u) (C : Type v) (M : Type*)
    [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
    [AddCommMonoid M] [Module R M] where
  coact : M →ₗ[R] M ⊗[R] C
  coassoc : (TensorProduct.assoc R M C C) ∘ₗ coact.rTensor C ∘ₗ coact =
    Coalgebra.comul.lTensor M ∘ₗ coact
  counit_coact : Coalgebra.counit.lTensor M ∘ₗ coact = (TensorProduct.mk R M R).flip 1
