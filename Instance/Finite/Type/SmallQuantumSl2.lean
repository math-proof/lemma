module
public import Def.v1.Atlas.TensorCategories.code.QuantumSl2Concrete
@[expose] public section


namespace SmallQuantumSl2

section

variable {n : ℕ} {k : Type*} [Field k]

/-- `SmallQuantumSl2 n k` is a finite `k`-module. -/
noncomputable instance : Module.Finite k (SmallQuantumSl2 n k) :=
  Module.Finite.equiv toFunEquiv.symm

end

end SmallQuantumSl2
