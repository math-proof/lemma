module
public import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
@[expose] public section
open Bool Nat Int List Lean


instance instTensorPart2_LE_Tensor [LE α] : LE (Tensor α s) where
  le A B := A.data ≤ B.data

instance instTensorPart2_LE_NDArray [LE α] : LE (NDArray α s) where
  le A B := A.data ≤ B.data
