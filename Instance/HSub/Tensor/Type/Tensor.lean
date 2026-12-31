module
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_HSub_Tensor_Type_Tensor [Sub α] : HSub (Tensor α s) α (Tensor α s) where
  hSub A b := ⟨A.data - b⟩

instance instTensorPart2_HSub_NDArray_Type_NDArray [Sub α] : HSub (NDArray α s) α (NDArray α s) where
  hSub A b := ⟨fun i => A.data i - b⟩
