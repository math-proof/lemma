module
public import Def.v1.Atlas.TensorCategories.code.TaftConcrete.Part2
@[expose] public section


namespace TaftAlgebraType

section

variable {k : Type*} [Field k] {n : ℕ} [NeZero n] {q : k}

/-- The natural-number cast in `TaftAlgebraType` lives entirely at the origin index. -/
noncomputable instance : NatCast (TaftAlgebraType n q k) where
  natCast c := ⟨fun ij => if ij = zp then (c : k) else 0⟩

end

end TaftAlgebraType
