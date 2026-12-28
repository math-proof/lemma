module
public import Theorem.v1.Atlas.TensorCategories.code.TaftConcrete.Part4
public import Theorem.Category.Atlas.v1.TensorCategories.code.TaftConcrete
public import Def.v1.Atlas.TensorCategories.code.HopfAlgebraExamples.Part2
public import Def.v1.Atlas.TensorCategories.code.TaftHopfInstance
public import Theorem.v1.Atlas.TensorCategories.code.TaftHopfInstance
public import Instance.v1.Atlas.TensorCategories.code.TaftHopfInstance
@[expose] public section
open Coalgebra HopfAlgebra
open scoped TensorProduct


namespace TaftAlgebraType

variable (k : Type*) [Field k] (n : ℕ) [NeZero n] (q : k) [Fact (q ^ n = 1)]

local notation "A" => TaftAlgebraType n q k

variable [TaftHopfData k n q]

/-- The Taft algebra is a coalgebra over `k`. -/
noncomputable instance taftCoalgebra [TaftHopfData k n q] :
    Coalgebra k A where
  coassoc := taft_coassoc k n q
  rTensor_counit_comp_comul := taft_rTensor_counit k n q
  lTensor_counit_comp_comul := taft_lTensor_counit k n q

end TaftAlgebraType
