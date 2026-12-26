module
public import Structure.Data.Tensor.Defs
@[expose] public section


instance instTensorPart2_Pow_NDArray_Int [Pow α ℤ] : Pow (NDArray α s) ℤ where
  pow X n := ⟨fun i => X.data i ^ n⟩
