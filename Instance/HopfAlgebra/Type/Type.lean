module
public import Theorem.v1.Atlas.TensorCategories.code.TaftConcrete.Part4
public import Theorem.Category.Atlas.v1.TensorCategories.code.TaftConcrete
public import Def.v1.Atlas.TensorCategories.code.HopfAlgebraExamples.Part2
public import Def.v1.Atlas.TensorCategories.code.TaftHopfInstance
public import Theorem.v1.Atlas.TensorCategories.code.TaftHopfInstance
public import Theorem.v1.Atlas.TensorCategories.code.TaftHopfInstance.Part2
public import Instance.Coalgebra.Type.Type
public import Instance.Bialgebra.Type.Type
public import Instance.HopfAlgebraStruct.Type.Type
@[expose] public section
open Coalgebra HopfAlgebra
open scoped TensorProduct


namespace TaftAlgebraType

variable (k : Type*) [Field k] (n : ℕ) [NeZero n] (q : k) [Fact (q ^ n = 1)]

local notation "A" => TaftAlgebraType n q k

variable [TaftHopfData k n q]

/-- The Taft algebra is a Hopf algebra over `k`. -/
noncomputable instance taftHopfAlgebra [TaftHopfData k n q] :
    HopfAlgebra k A where
  mul_antipode_rTensor_comul := taft_hopf_rTensor k n q
  mul_antipode_lTensor_comul := taft_hopf_lTensor k n q

end TaftAlgebraType
