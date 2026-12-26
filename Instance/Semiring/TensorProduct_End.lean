module
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
@[expose] public section
open Coalgebra CategoryTheory in


/-- The tensor product `End(F) ⊗_k End(F)` is itself a (semi)ring via the tensor product
of algebras. -/
noncomputable instance instSemiringEndTensor {k : Type u} [CommRing k]
    {C : Type v} [Category.{w} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    {F : C ⥤ ModuleCat.{u} k} [F.Monoidal] [F.Faithful] :
    Semiring (TensorProduct k (End F) (End F)) :=
  Algebra.TensorProduct.instSemiring
