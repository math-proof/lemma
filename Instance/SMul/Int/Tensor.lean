module
public import Structure.Data.Tensor.Defs
@[expose] public section


instance instTensorPart2_SMul_Int_NDArray [SMul ℤ α] : SMul ℤ (NDArray α s) where
  smul n X := ⟨fun i => n • X.data i⟩
