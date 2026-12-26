module
public import Structure.Data.Tensor.Defs
@[expose] public section


instance instTensorPart2_Sub_NDArray [Sub α] : Sub (NDArray α s) where
  sub A B := ⟨fun i => A.data i - B.data i⟩
