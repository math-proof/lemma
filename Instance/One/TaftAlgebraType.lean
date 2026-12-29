module
public import Def.v1.Atlas.TensorCategories.code.TaftConcrete.Part2
@[expose] public section


namespace TaftAlgebraType

section

variable {k : Type*} [Field k] {n : ℕ} [NeZero n] {q : k}

/-- The unit element `1` of `TaftAlgebraType`: the indicator function of the origin index. -/
noncomputable instance : One (TaftAlgebraType n q k) where
  one := ⟨fun ij => if ij = zp then 1 else 0⟩

end

end TaftAlgebraType
