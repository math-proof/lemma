module
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_HMul_Tensor_Type_Tensor [Mul α] : HMul (Tensor α s) α (Tensor α s) where
  hMul A b := ⟨A.data * b⟩

instance instTensorPart2_HMul_NDArray_Type_NDArray [Mul α] : HMul (NDArray α s) α (NDArray α s) where
  hMul A b := ⟨fun i => A.data i * b⟩
