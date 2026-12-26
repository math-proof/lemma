module
public import Structure.Data.Tensor.Defs
@[expose] public section


instance instTensorPart2_SMul_Nat_NDArray [SMul ℕ α] : SMul ℕ (NDArray α s) where
  smul n X := ⟨fun i => n • X.data i⟩
