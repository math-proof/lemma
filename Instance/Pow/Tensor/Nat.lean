module
public import Structure.Data.Tensor.Defs
@[expose] public section


instance instTensorPart2_Pow_NDArray_Nat [Pow α ℕ] : Pow (NDArray α s) ℕ where
  pow X n := ⟨fun i => X.data i ^ n⟩
