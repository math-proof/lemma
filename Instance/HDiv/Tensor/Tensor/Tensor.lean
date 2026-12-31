module
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_HDiv_Tensor_Tensor_Tensor [Div α] : HDiv (Tensor α s) (Tensor α []) (Tensor α s) where
  hDiv A b := ⟨A.data / b.data[0]⟩

instance instTensorPart2_HDiv_NDArray_NDArray_NDArray [Div α] : HDiv (NDArray α s) (NDArray α []) (NDArray α s) where
  hDiv A b := ⟨fun i => A.data i / b.data ⟨0, by simp⟩⟩
