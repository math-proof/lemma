module
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_HMul_Tensor_Tensor_Tensor [Mul α] : HMul (Tensor α s) (Tensor α []) (Tensor α s) where
  hMul A b := ⟨A.data * b.data[0]⟩

instance instTensorPart2_HMul_NDArray_NDArray_NDArray [Mul α] : HMul (NDArray α s) (NDArray α []) (NDArray α s) where
  hMul A B := ⟨fun i => A.data i * B.data ⟨0, by simp⟩⟩
