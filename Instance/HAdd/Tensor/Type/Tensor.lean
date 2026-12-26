module
public import Def.Data.Tensor.Defs.Part2
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_HAdd_Tensor_Type_Tensor [Add α] : HAdd (Tensor α s) α (Tensor α s) where
  hAdd A b := ⟨A.data + b⟩

instance instTensorPart2_HAdd_NDArray_Type_NDArray [Add α] : HAdd (NDArray α s) α (NDArray α s) where
  hAdd A b := ⟨fun i => A.data i + b⟩
