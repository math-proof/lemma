module
public import Instance.Bialgebra.Type.SmallQuantumSl2Alg
@[expose] public section


namespace SmallQuantumSl2.SmallQuantumSl2Alg

section

variable {n : ℕ} {k : Type*} [Field k]
variable (n : ℕ) (k : Type*) [Field k] (q : k)
variable {n : ℕ} {k : Type*} [Field k] {q : k}

/-- Given `SmallQuantumSl2HopfData`, the small quantum algebra becomes a `k`-Hopf algebra. -/
noncomputable instance instHopfAlgebra [hd : SmallQuantumSl2HopfData n k q] :
    HopfAlgebra k (SmallQuantumSl2Alg n k q) := by
  letI : HopfAlgebraStruct k (SmallQuantumSl2Alg n k q) := ⟨hd.antipodeLin⟩
  exact HopfAlgebra.mk hd.mul_antipode_rTensor_axiom hd.mul_antipode_lTensor_axiom

end

end SmallQuantumSl2.SmallQuantumSl2Alg
