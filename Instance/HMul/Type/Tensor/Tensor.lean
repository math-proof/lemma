module
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_HMul_Type_Tensor_Tensor [Mul α] : HMul α (Tensor α s) (Tensor α s) where
  hMul a B := ⟨a * B.data⟩

instance instTensorPart2_HMul_Type_NDArray_NDArray [Mul α] : HMul α (NDArray α s) (NDArray α s) where
  hMul a B := ⟨fun i => a * B.data i⟩
