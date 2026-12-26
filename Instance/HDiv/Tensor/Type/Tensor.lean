module
public import Def.Data.Tensor.Defs.Part2
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_HDiv_Tensor_Type_Tensor [Div α] : HDiv (Tensor α s) α (Tensor α s) where
  hDiv A b := ⟨A.data / b⟩

instance instTensorPart2_HDiv_NDArray_Type_NDArray [Div α] : HDiv (NDArray α s) α (NDArray α s) where
  hDiv A b := ⟨fun i => A.data i / b⟩
