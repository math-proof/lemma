module
public import Def.v1.Atlas.TensorCategories.code.TaftConcrete
@[expose] public section


namespace TaftAlgebraType

section

variable {k : Type*} [Field k] {n : ℕ} [NeZero n] {q : k}

/-- Multiplication on the Taft algebra: convolution against the basis structure constants. -/
noncomputable instance : Mul (TaftAlgebraType n q k) where
  mul a b := ⟨fun m => ∑ ij : Fin n × Fin n, ∑ cd : Fin n × Fin n,
    a.coeff ij * b.coeff cd * basisMul q ij cd m⟩

end

end TaftAlgebraType
