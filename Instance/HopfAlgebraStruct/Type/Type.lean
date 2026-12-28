module
public import Instance.Bialgebra.Type.Type
@[expose] public section
open Coalgebra HopfAlgebra
open scoped TensorProduct


namespace TaftAlgebraType

variable (k : Type*) [Field k] (n : ℕ) [NeZero n] (q : k) [Fact (q ^ n = 1)]

local notation "A" => TaftAlgebraType n q k

variable [TaftHopfData k n q]

/-- `HopfAlgebraStruct k A` providing the antipode via `taftAntipodeLM`. -/
noncomputable instance taftHopfAlgebraStruct [TaftHopfData k n q] :
    HopfAlgebraStruct k A where
  antipode := taftAntipodeLM k n q

end TaftAlgebraType
