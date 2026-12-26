module
public import Mathlib.RingTheory.Bialgebra.Basic
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
@[expose] public section
open Coalgebra CategoryTheory in


/-- The tensor product `End(F) ⊗_k End(F)` is a `k`-algebra. -/
noncomputable instance instAlgebraEndTensor {k : Type u} [CommRing k]
    {C : Type v} [Category.{w} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    {F : C ⥤ ModuleCat.{u} k} [F.Monoidal] [F.Faithful] :
    Algebra k (TensorProduct k (End F) (End F)) :=
  Algebra.TensorProduct.instAlgebra
