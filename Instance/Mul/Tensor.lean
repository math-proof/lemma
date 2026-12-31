module
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
public import Structure.Torch.Tensor.FunctionSize
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_Mul_Tensor [Mul α] : Mul (Tensor α s) where
  mul A B := ⟨A.data * B.data⟩

instance instTensorPart2_Mul_NDArray [Mul α] : Mul (NDArray α s) where
  mul A B := ⟨fun i => A.data i * B.data i⟩

instance instTorchTensorMul {α : Type _} {s : List Nat} [Mul α] : Mul (Torch.Tensor α s) where
  mul A B := ⟨fun i => A.data i * B.data i⟩
