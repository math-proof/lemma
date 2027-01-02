module
public import Structure.Data.Tensor.Defs
public import Structure.Torch.Tensor.FunctionSize
@[expose] public section


instance instTensorPart2_Sub_NDArray [Sub α] : Sub (NDArray α s) where
  sub A B := ⟨fun i => A.data i - B.data i⟩

instance instSubTorchTensor {α : Type _} {s : List Nat} [Sub α] : Sub (Torch.Tensor α s) where
  sub A B := ⟨fun i => A.data i - B.data i⟩
