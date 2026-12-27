module
public import Instance.Finite.Type.SmallQuantumSl2
@[expose] public section


namespace SmallQuantumSl2

section

variable {n : ℕ} {k : Type*} [Field k]

/-- `SmallQuantumSl2 n k` is finite-dimensional over `k`. -/
instance finiteDimensional : FiniteDimensional k (SmallQuantumSl2 n k) := inferInstance

end

end SmallQuantumSl2
