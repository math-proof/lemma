module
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
public import Theorem.Category.Atlas.v1.TensorCategories.code.FrobeniusPerron
public import Lemma.Category.Atlas.v1.TensorCategories.code.QuasiTensorFunctor
public import Theorem.Category.Atlas.v1.TensorCategories.code.RegularObject
public import Abbrev.v1.Atlas.TensorCategories.code.FiniteTensorCategory
public import Structure.CategoryTheory.FPdimFunction.Function_Real.EqFpDimTensorUnit_1.All_GtFpDim_0.All_EqFpDim_MulFpDimS.All_FunctionNonempty_EqFpDimS
@[expose] public section
open scoped TensorProduct


namespace CategoryTheory

universe w₀
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [FiniteTensorCategory k C]
section
variable {C : Type u} [Category.{v} C]
/-- A monoidal category equipped with a Grothendieck fusion ring structure and a
compatible Frobenius-Perron dimension function lifted from the abstract fusion ring data.
-/
class HasGrothendieckFusionRing (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  ι : Type*
  [ι_decidableEq : DecidableEq ι]
  [ι_fintype : Fintype ι]
  [ι_nonempty : Nonempty ι]
  [ι_hasPF : FusionRing.HasPerronFrobeniusProperty ι]
  fusionRing : FusionRing ι
  liftFPdimData : fusionRing.FPdimData → FPdimFunction (C := C)
  fpDimFunction_eq : ∀ (fpd : fusionRing.FPdimData) (d : FPdimFunction (C := C)) (X : C),
    d.fpDim X = (liftFPdimData fpd).fpDim X
end

end CategoryTheory
