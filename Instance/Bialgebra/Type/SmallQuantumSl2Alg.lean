module
public import Class.v1.Atlas.TensorCategories.code.QuantumSl2Concrete
@[expose] public section


namespace SmallQuantumSl2.SmallQuantumSl2Alg

section

variable {n : ℕ} {k : Type*} [Field k]
variable (n : ℕ) (k : Type*) [Field k] (q : k)
variable {n : ℕ} {k : Type*} [Field k] {q : k}

/-- Given `SmallQuantumSl2HopfData`, the small quantum algebra becomes a `k`-bialgebra. -/
noncomputable instance instBialgebra [hd : SmallQuantumSl2HopfData n k q] :
    Bialgebra k (SmallQuantumSl2Alg n k q) :=
  Bialgebra.ofAlgHom hd.comulHom hd.counitHom
    hd.coassoc_axiom hd.rTensor_counit_axiom hd.lTensor_counit_axiom

end

end SmallQuantumSl2.SmallQuantumSl2Alg
