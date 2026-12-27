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
public import Class.RightComodule.Type.Type.Type.CommSemiring.AddCommMonoid.Module.Coalgebra.AddCommMonoid.Module
@[expose] public section


instance Coalgebra.regularRightComodule (R : Type u) (C : Type v)
    [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C] :
    RightComodule R C C where
  coact := Coalgebra.comul
  coassoc := Coalgebra.coassoc
  counit_coact := Coalgebra.lTensor_counit_comp_comul
