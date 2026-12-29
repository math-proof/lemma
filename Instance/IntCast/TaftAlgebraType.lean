module
public import Def.v1.Atlas.TensorCategories.code.TaftConcrete.Part2
@[expose] public section


namespace TaftAlgebraType

section

variable {k : Type*} [Field k] {n : ℕ} [NeZero n] {q : k}

/-- The integer cast in `TaftAlgebraType` lives entirely at the origin index. -/
noncomputable instance : IntCast (TaftAlgebraType n q k) where
  intCast c := ⟨fun ij => if ij = zp then (c : k) else 0⟩

end

end TaftAlgebraType
